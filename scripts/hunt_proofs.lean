/-
hunt_proofs.lean OUT VERDICTS SEED COUNT ONLY MODULE.. +PREFIX..
Changes COUNT theorems and definitions out of the modules below the prefixes,
asks this Lean's kernel about each and exports them unchecked, with all that
they need. VERDICTS gets "NAME accept|reject KIND ORIGINAL" for each. With a
number for ONLY, not "all", just that one is exported. See hunt_proofs.py.
-/
import Lean
import LeanExport.Basic
open Lean

structure State where
  g : StdGen
  /-- the constants, subterms and level parameters of the declaration at hand -/
  consts : Array Name
  subs : Array Expr
  lps : List Name

abbrev G := StateM State

def rnd (n : Nat) : G Nat := modifyGet fun s =>
  let (k, g) := randNat s.g 0 (n - 1); (k, { s with g })
def pick [Inhabited α] (a : Array α) : G α := do return a[← rnd a.size]!

/-- The distinct subterms of `e`. -/
partial def collect (e : Expr) (seen : Std.HashSet Expr) (out : Array Expr) : Std.HashSet Expr × Array Expr :=
  if seen.contains e || out.size > 4000 then (seen, out) else
  let seen := seen.insert e
  let out := out.push e
  let go2 a b (so : Std.HashSet Expr × Array Expr) := let (s, o) := collect a so.1 so.2; collect b s o
  match e with
  | .app f a => go2 f a (seen, out)
  | .lam _ t b _ | .forallE _ t b _ => go2 t b (seen, out)
  | .letE _ t v b _ => let (s, o) := go2 t v (seen, out); collect b s o
  | .mdata _ e => collect e seen out
  | .proj _ _ e => collect e seen out
  | _ => (seen, out)

/-- Replace the first occurrence met of `x` by `y`, not looking at others. The
state says whether it is done, and holds the subterms known to be without `x`:
walking a shared one again and again can take all memory. -/
partial def repl1 (e x y : Expr) : StateM (Bool × Std.HashSet Expr) Expr := do
  if (← get).1 || (← get).2.contains e then return e
  if e == x then modify fun s => (true, s.2); return y
  let e' ← match e with
    | .app f a => let f' ← repl1 f x y; pure (.app f' (← repl1 a x y))
    | .lam n t b i => let t' ← repl1 t x y; pure (.lam n t' (← repl1 b x y) i)
    | .forallE n t b i => let t' ← repl1 t x y; pure (.forallE n t' (← repl1 b x y) i)
    | .letE n t v b d => let t' ← repl1 t x y; let v' ← repl1 v x y; pure (.letE n t' v' (← repl1 b x y) d)
    | .mdata d e => pure (.mdata d (← repl1 e x y))
    | .proj s i e => pure (.proj s i (← repl1 e x y))
    | _ => return e
  if (← get).1 then return e'
  modify fun s => (false, s.2.insert e)
  return e

def mutLevel (l : Level) : G Level := do
  match ← rnd 5 with
  | 0 => return .succ l
  | 1 => return .zero
  | 2 => return .imax l (.succ .zero)
  | 3 => match (← get).lps with
    | [] => return .succ .zero
    | ps => return .param (← pick ps.toArray)
  | _ => match l with
    | .succ l => return l
    | .max a _ | .imax a _ => return a
    | _ => return .succ (.succ l)

-- Lean 4.36 has no third kind of literal
set_option match.ignoreUnusedAlts true in
/-- One changed version of the subterm `x`, or none, with the kind of change. -/
def change (env : Environment) (x : Expr) : G (Option (Expr × String)) := do
  let s ← get
  match x with
  | .bvar i =>
    let down := (← rnd 2) == 0
    return some (.bvar (if i == 0 then 1 else if down then i - 1 else i + 1), "bvar")
  | .fvar _ | .mvar _ | .mdata .. => return none
  | .sort l => return some (.sort (← mutLevel l), "sort")
  | .lit (.natVal n) => return some (.lit (.natVal (n + 1)), "nat")
  | .lit (.strVal t) => return some (.lit (.strVal (t ++ "a")), "str")
  | .lit _ => return none
  | .const n us =>
    if us != [] && (← rnd 2) == 0 then
      let k ← rnd us.length
      return some (.const n (us.set k (← mutLevel us[k]!)), "level")
    let some ci := env.find? n | return none
    for _ in [0:20] do
      let m ← pick s.consts
      if m != n then
        if let some cm := env.find? m then
          if cm.levelParams.length == us.length && (cm.type.getForallBinderNames.length == ci.type.getForallBinderNames.length) then
            return some (.const m us, "const")
    return none
  | .proj t i e => return some (.proj t (if i == 0 then 1 else i - 1) e, "proj")
  | .lam n t b i =>
    match ← rnd 3 with
    | 0 => return some (b.lowerLooseBVars 1 1, "drop-lam")
    | 1 => return some (.lam n (← pick (s.subs.filter fun u => u.looseBVarRange ≤ t.looseBVarRange)) b i, "domain")
    | _ => return some (.letE n t (← pick (s.subs.filter fun u => u.looseBVarRange ≤ x.looseBVarRange)) b false, "lam-let")
  | .forallE n t b i =>
    match ← rnd 2 with
    | 0 => return some (.forallE n (← pick (s.subs.filter fun u => u.looseBVarRange ≤ t.looseBVarRange)) b i, "pi-domain")
    | _ => return some (.lam n t b i, "pi-lam")
  | .letE n t v b d =>
    match ← rnd 2 with
    | 0 => return some (.letE n t (← pick (s.subs.filter fun u => u.looseBVarRange ≤ v.looseBVarRange)) b d, "let-value")
    | _ => return some (.app (.lam n t b .default) v, "let-beta")
  | .app f a =>
    let args := x.getAppArgs
    match ← rnd 6 with
    | 0 => -- another argument of the same application
      let i ← rnd args.size
      let j ← rnd args.size
      if args[i]! == args[j]! then return none
      return some (mkAppN x.getAppFn (args.set! i args[j]!), "arg-copy")
    | 1 =>
      if args.size < 2 then return none
      let i ← rnd (args.size - 1)
      if args[i]! == args[i+1]! then return none
      return some (mkAppN x.getAppFn ((args.set! i args[i+1]!).set! (i+1) args[i]!), "arg-swap")
    | 2 => return some (f, "arg-drop")
    | 3 => -- some other subterm as the argument
      return some (.app f (← pick (s.subs.filter fun u => u.looseBVarRange ≤ a.looseBVarRange)), "arg-other")
    | 4 => -- the same argument behind a redex: still right
      return some (.app f (.app (.lam `x (.sort .zero) (a.liftLooseBVars 0 1) .default) (.const ``True [])), "arg-redex")
    | _ => -- unfold the head: still right
      if let .const n us := x.getAppFn then
        if let some (.defnInfo d) := env.find? n then
          return some ((d.value.instantiateLevelParams d.levelParams us).beta args, "unfold")
      return none

/-- Swap the sides of the conclusion, or claim it by reflexivity. -/
partial def byRfl (ty : Expr) : Option Expr :=
  match ty with
  | .forallE n t b i => (byRfl b).map (.lam n t · i)
  | _ => match ty.getAppFnArgs with
    | (``Eq, #[α, a, _]) => match ty.getAppFn with | .const _ us => some (mkApp2 (.const ``Eq.refl us) α a) | _ => none
    | (``HEq, #[α, a, _, _]) => match ty.getAppFn with | .const _ us => some (mkApp2 (.const ``HEq.refl us) α a) | _ => none
    | (``Iff, #[a, _]) => some (.app (.const ``Iff.refl []) a)
    | _ => none

def mutant (env : Environment) (ci : ConstantInfo) (others : Array ConstantInfo) : G (Option (Expr × Expr × String)) := do
  let ty := ci.type
  let some val := ci.value? (allowOpaque := true) | return none
  let (seen, a) := collect ty {} #[]
  let nt := a.size
  let (_, a) := collect val seen a
  let cs := a.filterMap fun | .const n _ => some n | _ => none
  modify fun s => { s with consts := cs, subs := a, lps := ci.levelParams }
  match ← rnd 12 with
  | 0 | 1 => -- the statement by reflexivity
    let some v := byRfl ty | return none
    return some (ty, v, "rfl")
  | 2 => -- the proof of a similar statement
    let o ← pick others
    if o.levelParams.length != ci.levelParams.length then return none
    let some v := o.value? (allowOpaque := true) | return none
    return some (ty, v.instantiateLevelParams o.levelParams (ci.levelParams.map .param), "other-proof")
  | 3 | 4 => -- change the statement
    if nt == 0 then return none
    let x := a[← rnd nt]!
    let some (y, k) ← change env x | return none
    let (ty', done, _) := (repl1 ty x y).run (false, {})
    if !done || ty' == ty then return none
    return some (ty', val, "type:" ++ k)
  | 5 => -- change both, so that only a claim by reflexivity could tell
    let x := a[← rnd nt]!
    let some (y, k) ← change env x | return none
    let (ty', done, _) := (repl1 ty x y).run (false, {})
    if !done then return none
    let some v := byRfl ty' | return none
    return some (ty', v, "rfl:" ++ k)
  | _ =>
    let x ← pick a
    let some (y, k) ← change env x | return none
    let (v', done, _) := (repl1 val x y).run (false, {})
    if !done || v' == val then return none
    return some (ty, v', k)

unsafe def main (args : List String) : IO Unit := do
  let out :: ver :: seed :: count :: only :: rest := args | throw (IO.userError "wrong arguments")
  initSearchPath (← findSysroot)
  let rs := rest.filter (fun s => !s.startsWith "+")
  let ps := (rest.filter (fun s => s.startsWith "+")).map fun s => (String.ofList (s.toList.drop 1)).toName
  let env0 ← importModules (rs.toArray.map fun r => {module := r.toName}) {} 0
  let mut pool : Array ConstantInfo := #[]
  for (c, ci) in env0.constants.toList do
    if let some i := env0.getModuleIdxFor? c then
      if ps.any (fun p => p.isPrefixOf env0.header.moduleNames[i.toNat]!) then
        if !ci.isUnsafe && !ci.isPartial then
          if let some v := ci.value? (allowOpaque := true) then
            if v.approxDepth < 200 then pool := pool.push ci
  pool := pool.qsort fun a b => Name.quickLt a.name b.name
  IO.println s!"{pool.size} declarations to change"
  let want := count.toNat!
  let mut st : State := { g := mkStdGen seed.toNat!, consts := #[], subs := #[], lps := [] }
  let mut env := env0
  let h ← IO.FS.Handle.mk ver .write
  let mut n := 0
  let mut tries := 0
  -- the kernel gives up on a declaration after two seconds
  let cur ← IO.mkRef (none : Option (IO.CancelToken × Nat))
  let _ ← IO.asTask (prio := .dedicated) do
    while true do
      IO.sleep 100
      if let some (tk, t0) ← cur.get then
        if (← IO.monoMsNow) > t0 + 2000 then tk.set
  let mut names : List Name := []
  while n < want && tries < 20 * want do
    tries := tries + 1
    let (i, st') := (rnd pool.size).run st
    let ci := pool[i]!
    -- theorems more often than definitions
    let lo := i - min i 20
    let (m, st'') := (mutant env0 ci (pool.extract lo (i + 20))).run st'
    st := st''
    let some (ty, v, kind) := m | continue
    let nm := .num `LojokMut n
    let isThm := ci matches .thmInfo _
    let d := if isThm then Declaration.thmDecl { name := nm, levelParams := ci.levelParams, type := ty, value := v }
      else Declaration.defnDecl { name := nm, levelParams := ci.levelParams, type := ty, value := v, hints := .regular 1, safety := .safe }
    if (ty.hasLooseBVars || v.hasLooseBVars) && tries % 10 != 0 then continue
    let hb ← IO.getNumHeartbeats
    let tk ← IO.CancelToken.new
    cur.set (some (tk, ← IO.monoMsNow))
    let r := env0.toKernelEnv.addDeclCore (hb + 40000000).toUSize 4000 d (some tk)
    cur.set none
    let got? := match r with
      | .ok _ => some "accept"
      | .error .deterministicTimeout | .error .deepRecursion | .error .excessiveMemory | .error .interrupted => none
      | .error _ => some "reject"
    let some got := got? | continue
    match Lean.Environment.addDeclCore env 0 10000 d none (doCheck := false) with
    | .ok e => env := e
    | .error _ => continue
    h.putStrLn s!"{nm} {got} {kind} {ci.name}"
    names := nm :: names
    n := n + 1
  h.flush
  IO.println s!"{n} made in {tries} tries"
  let o ← IO.FS.Handle.mk out .write
  let stdout ← IO.setStdout (.ofHandle o)
  LeanExport.dumpEnv env (some (if only == "all" then names.reverse else [.num `LojokMut only.toNat!]))
  discard <| IO.setStdout stdout
  o.flush
  -- the watchdog task would keep the process alive
  IO.Process.exit 0
