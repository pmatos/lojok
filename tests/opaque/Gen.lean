/-
Writes the exports of this directory, with the verdicts of the kernel that
runs it. The names of the files in format 3.1 end in _31.

    lean Gen.lean        # with Lean 4.38.0-rc1 and with 4.36.0, in tests/opaque

An opaque constant never unfolds, so two applications of it are equal only
when their arguments are, whether its hidden body reads them or not. Each
statement is claimed by reflexivity.
-/
import Lean
import LeanExport.Basic
open Lean Meta Elab Command Term

def reflProof : Expr → Expr
  | .forallE n t b i => .lam n t (reflProof b) i
  | e => mkApp2 (.const ``Eq.refl e.getAppFn.constLevels!) (e.getArg! 0) (e.getArg! 1)

syntax "accept " ident " : " term : command
syntax "reject " ident " : " term : command

def claim (n : Name) (t : Term) (ok : Bool) : TermElabM Unit := do
  let ty ← elabType t
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let d := Declaration.thmDecl { name := n, levelParams := [], type := ty, value := reflProof ty }
  let env ← getEnv
  let got := (Lean.Environment.addDeclCore env 0 10000 d none).toOption.isSome
  unless got == ok do throwError "{n}: the kernel says {got}"
  let env ← ofExceptKernelException <| Lean.Environment.addDeclCore env 0 10000 d none (doCheck := false)
  let file := n.toString ++ (if Lean.versionString.startsWith "4.36" then "_31" else "")
  let out ← IO.FS.Handle.mk (file ++ ".ndjson") .write
  let stdout ← IO.setStdout (.ofHandle out)
  LeanExport.dumpEnv env (some [n])
  discard <| IO.setStdout stdout
  IO.FS.writeFile (file ++ ".yaml") s!"outcome: {if ok then "accept" else "reject"}\n"

elab_rules : command
  | `(accept $n : $t) => liftTermElabM <| claim n.getId t true
  | `(reject $n : $t) => liftTermElabM <| claim n.getId t false

inductive N where | z | s (n : N)
structure Pair where (x y : N)
def one := N.s .z

opaque hidden (_ : N) : N := .z
opaque second (_ b : N) : N := b
opaque typed (α : Type) (_ : α) (n : N) : N := n
opaque prop (_ : N) : Prop := True
opaque type (_ : Type) : Type := N
opaque pair (a : N) : Pair := ⟨.z, a⟩
opaque withProof (p : Prop) (_ : p) (n : N) : N := n
opaque nested (_ : N) : N → N := fun _ => .z
def through (a b : N) : N := second a b
def unread (_ b : N) : N := b

reject opaque_unread : ∀ a b : N, hidden a = hidden b
reject opaque_unread_closed : hidden .z = hidden one
reject opaque_unread_first : ∀ a b c : N, second a c = second b c
reject opaque_read : ∀ a b c : N, second c a = second c b
reject opaque_typed : ∀ a b c : N, typed N a c = typed N b c
reject opaque_type_differs : ∀ c : N, typed N .z c = typed Pair (.mk .z .z) c
reject opaque_prop : ∀ a b : N, prop a = prop b
reject opaque_type : type N = type Pair
reject opaque_projection : ∀ a b : N, (pair a).x = (pair b).x
reject opaque_behind_definition : ∀ a b c : N, through a c = through b c
reject opaque_as_function : ∀ a b : N, nested a = nested b
reject opaque_over_applied : ∀ a b c : N, nested a c = nested b c
reject opaque_as_argument : ∀ a b c : N, second (hidden a) c = second (hidden b) c
reject opaque_body : hidden .z = .z
reject opaque_different_statement : ∀ (p q : Prop) (h : p) (g : q) (n : N), withProof p h n = withProof q g n
accept opaque_same : ∀ a b : N, second a b = second a b
accept opaque_same_after_unfolding : ∀ a b c : N, second (unread a c) b = second (unread b c) b
accept opaque_proofs : ∀ (p : Prop) (h g : p) (n : N), withProof p h n = withProof p g n
accept definition_unread : ∀ a b c : N, unread a c = unread b c
