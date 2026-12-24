/-
Writes the exports of this directory, with the verdicts of the kernel that
runs it. The names of the files in format 3.1 end in _31.

    lean Gen.lean        # with Lean 4.38.0-rc1 and with 4.36.0, in tests/deep

Terms under more than 63 binders that read the outer ones (far_), and types
in which the variable of a redex is replaced (redex_). What the fast engine
remembers of a term in one scope must not serve in another scope where a
variable that the term reads stands for something else.
-/
import Lean
import LeanExport.Basic
open Lean Meta Elab Command

inductive N where | z | s (n : N)
structure Pair where (x y : N)
inductive Same (a : N) : N → Prop where | refl : Same a a
inductive SameF (f : N → N) : (N → N) → Prop where | refl : SameF f f
inductive SameT (t : Type) : Type → Prop where | refl : SameT t t
axiom two (a b : N) : N
axiom onPair (p : Pair) : N
axiom Fam (a : N) : Type
axiom funs (f g : N → N) : N
axiom Good (t : Type) : Prop
axiom good (t : Type) : Good t
structure Box (t : Type) where n : N
axiom box (t : Type) : Box t
axiom any (t : Type) (a : t) : N
axiom one (a : N) : Fam a
axiom other (a : N) : Fam a

def N' : Expr := .const ``N []
def P' : Expr := .const ``Pair []
def two' (a b : Expr) : Expr := mkApp2 (.const ``two []) a b
def z' : Expr := .const ``N.z []
def s' (a : Expr) : Expr := .app (.const ``N.s []) a

def fam (a : Expr) : Expr := .app (.const ``Fam []) a

def lams (ts : List Expr) (b : Expr) : Expr := ts.foldr (fun t b => .lam `x t b .default) b
def pis (ts : List Expr) (b : Expr) : Expr := ts.foldr (fun t b => .forallE `x t b .default) b

/-- Add d, which the kernel must accept. -/
def need (d : Declaration) : CommandElabM Unit := do
  setEnv (← liftCoreM <| ofExceptKernelException <| Lean.Environment.addDeclCore (← getEnv) 0 10000 d none)

def define (n : Name) (t v : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .regular 1, safety := .safe }

/-- The large files come in one format only, they are about the same code. -/
def onlyNew (n : Name) : Bool := !Lean.versionString.startsWith "4.36" || (n.toString.splitOn "_large_").length == 1

/-- Write the export of a definition n : t := v, or of a theorem when t is a
proposition. -/
def claim (n : Name) (ok : Bool) (t v : Expr) (thm := true) : CommandElabM Unit := do
  let d := if thm then .thmDecl { name := n, levelParams := [], type := t, value := v } else define n t v
  unless onlyNew n do return
  let env ← getEnv
  let got := (Lean.Environment.addDeclCore env 0 10000 d none).toOption.isSome
  unless got == ok do throwError "{n}: the kernel says {got}"
  let env ← liftCoreM <| ofExceptKernelException <| Lean.Environment.addDeclCore env 0 10000 d none (doCheck := false)
  let file := n.toString ++ (if Lean.versionString.startsWith "4.36" then "_31" else "")
  let out ← IO.FS.Handle.mk (file ++ ".ndjson") .write
  let stdout ← IO.setStdout (.ofHandle out)
  LeanExport.dumpEnv env (some [n])
  discard <| IO.setStdout stdout
  IO.FS.writeFile (file ++ ".yaml") s!"outcome: {if ok then "accept" else "reject"}\n"

/-- How many arguments the functions below have. -/
def width := 100

/-- For a function of `width` arguments that reads some of them: two calls
that differ in argument i only are equal when it doesn't read i. -/
def farCalls (shape : String) (same : Expr) (t : Expr) (body : (Nat → Expr) → Expr) (reads others : List Nat) :
    CommandElabM Unit := do
  let f := Name.mkSimple ("far" ++ shape)
  let ts := List.replicate width N'
  need (define f (pis ts t) (lams ts (body fun i => .bvar (width - 1 - i))))
  for (is, ok) in [(reads, false), (others, true)] do
    for i in is do
      let call (x : Expr) := mkAppN (.const f []) ((Array.range width).map fun j => if j == i then x else .bvar 2)
      let ty := pis [N', N', N'] (mkApp2 same (call (.bvar 0)) (call (.bvar 1)))
      let refl := mkApp (.const (same.constName! ++ `refl) []) (call (.bvar 0))
      claim (.mkSimple s!"far_{shape}_{i}") ok ty (lams [N', N', N'] refl)

run_cmd do
  -- argument i is variable 99 - i, or one more below the lambda
  let far := [0, 20, 35, 36, 37, 60, 98]
  let others := [1, 34, 38, 99]
  let all (v : Nat → Expr) := far.foldl (fun e i => two' e (v i)) z'
  farCalls "app" (.const ``Same []) N' all far others
  farCalls "lam" (.const ``SameF []) (.forallE `y N' N' .default)
    (fun v => .lam `y N' (two' (all fun i => (v i).liftLooseBVars 0 1) (.bvar 0)) .default) far others
  farCalls "pi" (.const ``SameT []) (.sort 1)
    (fun v => .forallE `y (fam (all v)) (fam (all fun i => (v i).liftLooseBVars 0 1)) .default)
    far others
  farCalls "let" (.const ``Same []) N'
    (fun v => .letE `y N' (all v) (two' (.bvar 0) (all fun i => (v i).liftLooseBVars 0 1)) false) [0, 36, 98] [1, 99]

  -- two terms that read different variables of the same scope
  farCalls "lams" (.const ``Same []) N' (fun v =>
    let f (i : Nat) := .lam `y N' (two' (two' ((v 0).liftLooseBVars 0 1) ((v i).liftLooseBVars 0 1)) (.bvar 0)) .default
    mkApp2 (.const ``funs []) (f 20) (f 60)) [0, 20, 60] [1]
  -- a far variable in the domain, and only near ones in the codomain
  farCalls "near" (.const ``SameT []) (.sort 1)
    (fun v => .forallE `y (fam (v 0)) (fam (two' ((v 60).liftLooseBVars 0 1) ((v 98).liftLooseBVars 0 1))) .default) [0, 60, 98] [1, 61, 97]

-- Two lambdas that read arguments 0 and 1, which are always the same, and only
-- the first lambda counts. They trim one scope to different lengths.
run_cmd do
  let ff := Expr.forallE `y N' N' .default
  let lam (i : Nat) := Expr.lam `y N' (two' (.bvar (width - i)) (.bvar 0)) .default
  need (define `first (pis [ff, ff] ff) (lams [ff, ff] (.bvar 1)))
  need (define `farSkip (pis (.replicate width N') ff) (lams (.replicate width N') (mkApp2 (.const `first []) (lam 1) (lam 0))))
  for (kind, y, ok) in [("same", 0, true), ("differs", 1, false)] do
    let call (x : Nat) := mkAppN (.const `farSkip []) ((Array.range width).map fun j => .bvar (if j < 2 then x else 2))
    claim (.mkSimple s!"far_skip_{kind}") ok (pis [N', N', N'] (mkApp2 (.const ``SameF []) (call 0) (call y)))
      (lams [N', N', N'] (mkApp (.const ``SameF.refl []) (call 0)))

-- one term with an outer variable of the right type and then of another
run_cmd do
  let rest := List.replicate 80 N'
  for (shape, t, e) in [
      ("app", N', two' (.app (.const ``onPair []) (.bvar 80)) (.bvar 3)),
      ("lam", .forallE `y N' N' .default, .lam `y N' (two' (.app (.const ``onPair []) (.bvar 81)) (.bvar 3)) .default),
      ("proj", N', .proj ``Pair 1 (.bvar 80))] do
    for (kind, first, second, ok) in [("same", P', P', true), ("other", P', N', false), ("other_first", N', P', false)] do
      let fn (a : Expr) := pis (a :: rest) t
      let val (a : Expr) := lams (a :: rest) e
      let ty := mkApp2 (.const ``Prod [0, 0]) (fn first) (fn second)
      claim (.mkSimple s!"far_type_{shape}_{kind}") ok ty
        (mkApp4 (.const ``Prod.mk [0, 0]) (fn first) (fn second) (val first) (val second)) (thm := false)

/-- a below n constructors. -/
def tower (n : Nat) (a : Expr) : Expr := n.fold (fun _ _ e => s' e) a

/-- (fun x : t => (fun h : Good (T x) => z : Good (T x) → N)) v applied to
(fun x : t => (good (T x) : Good (T x))) w. Both types come from a redex, and
they are equal only when v and w are. When x stays behind in both, they look
equal. -/
def meet (t : Expr) (T : Expr) (v w : Expr) : Expr :=
  let g := Expr.app (.const ``Good []) T
  .app (.app (.lam `x t (.lam `h g z' .default) .default) v) (.app (.lam `x t (.app (.const ``good []) T) .default) w)

/-- (fun x : t => (box (T x) : Box (T x))) v, read by a projection. Its type is
not compared with any. -/
def unread (t : Expr) (T : Expr) (v : Expr) : Expr :=
  .proj ``Box 0 (.app (.lam `x t (.app (.const ``box []) T) .default) v)

-- In T, variable 0 is x, and the outer variables come after it.
run_cmd do
  let pi (e : Expr) := Expr.forallE `y N' (fam (two' (e.liftLooseBVars 0 1) (.bvar 0))) .default
  for (size, big) in [("small", 5), ("large", 4500)] do
    for (shape, T) in [
        ("first", fun x c => fam (two' (tower big x) (tower (big + 1) c))),
        ("last", fun x c => fam (two' (tower big c) x)),
        ("shared", fun x c => let u := two' x (tower 3 c); fam (two' (two' u (tower big c)) (two' (tower 2 c) u))),
        ("pi", fun x c => pi (two' x (tower big c))),
        ("domain", fun x c => .forallE `y (pi (two' (tower big c) x)) (pi (c.liftLooseBVars 0 1)) .default),
        ("lams", fun x c => fam (mkApp2 (.const ``funs [])
          (.lam `y N' (two' (x.liftLooseBVars 0 1) (.bvar 0)) .default)
          (.lam `y N' (two' (c.liftLooseBVars 0 1) (tower big (.bvar 0))) .default))),
        ("only", fun x _ => pi (tower (big - 5) x))] do
      if size == "large" && !["first", "shared", "pi"].contains shape then continue
      let T := T (.bvar 0) (.bvar 3)
      -- the outer variables c, a and b, seen from outside the redex
      for (kind, w, ok) in [("same", 1, true), ("differs", 0, false)] do
        -- the first ones are right and leave their caches behind
        let warm := two' (meet N' T (.bvar 1) (.bvar 1)) (meet N' T (.bvar 0) (.bvar 0))
        let v := two' (two' warm (s' warm)) (meet N' T (.bvar 1) (.bvar w))
        claim (.mkSimple s!"redex_{size}_{shape}_{kind}") ok (pis [N', N', N'] N') (lams [N', N', N'] v) (thm := false)
    -- the first ones have another type, which shares a part with T, so that
    -- what they leave behind is about that part only
    let c := Expr.bvar 3
    for (shape, T1, T) in [
        ("part", fam (two' (.bvar 0) (tower big c)), fam (two' (tower 2 c) (two' (.bvar 0) (tower big c)))),
        ("scope", pi (two' (.bvar 0) (tower big c)), pi (two' (tower big c) (.bvar 0)))] do
      for (kind, w, ok) in [("same", 1, true), ("differs", 0, false)] do
        let warm := two' (meet N' T1 (.bvar 1) (.bvar 1)) (meet N' T1 (.bvar 0) (.bvar 0))
        let v := two' (two' warm (s' warm)) (meet N' T (.bvar 1) (.bvar w))
        claim (.mkSimple s!"redex_{size}_{shape}_{kind}") ok (pis [N', N', N'] N') (lams [N', N', N'] v) (thm := false)
  let c := Expr.bvar 3
  let big := 4500
  -- what is remembered of a long walk must be about the variable it was for:
  -- the walks for a and b leave out what they compute
  do
    let part := two' (.bvar 0) (tower big c)
    let warm := two' (unread N' (fam part) (.bvar 1)) (unread N' (fam part) (.bvar 0))
    for (kind, w, ok) in [("same", 1, true), ("differs", 0, false)] do
      let v := two' (two' warm (s' warm)) (meet N' (fam (two' (tower 2 c) part)) (.bvar 1) (.bvar w))
      claim (.mkSimple s!"redex_large_walks_{kind}") ok (pis [N', N', N'] N') (lams [N', N', N'] v) (thm := false)
  -- long walks for variables of three types, and then for two of them at once
  do
    let t (i : Nat) := fam (tower i z')
    let val (c : Name) (i : Nat) := Expr.app (.const c []) (tower i z')
    let any (i : Nat) (x : Expr) := mkApp2 (.const ``any []) (t i) x
    let warm := (List.range 3).foldl (init := z') fun e i =>
      two' e (unread (t i) (fam (two' (any i (.bvar 0)) (tower (big + i) c))) (val ``one i))
    for (kind, c, ok) in [("same", ``one, true), ("differs", ``other, false)] do
      for (outer, inner) in [(1, 2), (2, 1)] do
        let T := fam (two' (tower big (any outer (.bvar 1))) (any inner (.bvar 0)))
        let both (b : Expr) (v : Expr) :=
          Expr.app (.lam `x (t outer) (.app (.lam `y (t inner) b .default) (val ``one inner)) .default) v
        let v := mkApp (both (.lam `h (.app (.const ``Good []) T) z' .default) (val ``one outer))
          (both (.app (.const ``good []) T) (val c outer))
        claim (.mkSimple s!"redex_large_three_{outer}{inner}_{kind}") ok (pis [N', N', N'] N') (lams [N', N', N'] (two' warm v)) (thm := false)
  -- Without outer variables, x is the only one in its environment, and the
  -- first one of its type.
  for (kind, c, ok) in [("same", ``one, true), ("differs", ``other, false)] do
    let t := fam (tower 3 z')
    let val (c : Name) := Expr.app (.const c []) (tower 3 z')
    claim (.mkSimple s!"redex_closed_{kind}") ok N'
      (meet t (pi (mkApp2 (.const ``any []) t (.bvar 0))) (val ``one) (val c)) (thm := false)

axiom FamNat (n : Nat) : Type
axiom Fact : Prop
axiom fact : Fact
axiom factOf (n : N) : Fact

-- T x is FamNat (2 ^ x), and x becomes a sum that has to be computed as soon
-- as it is an exponent. For that the recursor needs the type of a proof about
-- two functions, one of which has a redex. So types are inferred and compared
-- while x is being replaced.
run_cmd do
  let nat := Expr.const ``Nat []
  let factFn := Expr.forallE `y N' (.const ``Fact []) .default
  let lhs := Expr.lam `y N' (.app (.lam `u N' (.app (.const ``factOf []) (.bvar 0)) .default) (.bvar 0)) .default
  let rhs := Expr.lam `y N' (.const ``fact []) .default
  let eq := mkApp3 (.const ``Eq [0]) factFn lhs rhs
  need (.axiomDecl { name := `sameFacts, levelParams := [], type := eq, isUnsafe := false })
  let motive := Expr.lam `b factFn (.lam `h (mkApp3 (.const ``Eq [0]) factFn (lhs.liftLooseBVars 0 1) (.bvar 0)) nat .default) .default
  let sum (n : Nat) := mkApp2 (.const ``Nat.add [])
    (mkAppN (.const ``Eq.rec [1, 0]) #[factFn, lhs, motive, mkRawNatLit n, rhs, .const `sameFacts []]) (mkRawNatLit 1)
  let T := Expr.app (.const ``FamNat []) (mkApp2 (.const ``Nat.pow []) (mkRawNatLit 2) (.bvar 0))
  for (kind, n, ok) in [("same", 5, true), ("differs", 6, false)] do
    claim (.mkSimple s!"redex_nested_{kind}") ok N' (meet nat T (sum 5) (sum n)) (thm := false)
