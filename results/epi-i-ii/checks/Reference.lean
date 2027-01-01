import Comparator.I_II.SpecData
import EPIPartI
import EPIPair
import EPIIdeal
import EPIPaperIITransportDiffeomorphism
import EPISeam
import EPI.I_II.Expand

/-! Reconstruct a reference proposition from the six source statements.
Intentionally never import the module declaring the target theorem. -/
namespace EPI.I_II.ReferenceData
open Lean
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def symbol : Name → Symbol
  | .anonymous => #[]
  | .str n s => (symbol n).push (.s s)
  | .num n i => (symbol n).push (.n i)

def encLevel : Level → Except String U
  | .zero => .ok .z
  | .succ a => do return .s (← encLevel a)
  | .max a b => do return .m (← encLevel a) (← encLevel b)
  | .imax a b => do return .i (← encLevel a) (← encLevel b)
  | _ => .error "Unexpected universe parameter"

def kindCode : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

partial def verifyRow (f : IO.FS.Handle) (e : Expr) : StateT (Std.HashMap Expr Nat) IO Nat := do
  if let some k := (← get)[e]? then return k
  let go := verifyRow f
  let row : Node ← match e with
    | .bvar v => pure (.b v)
    | .sort l => pure (.s (← IO.ofExcept (encLevel l)))
    | .const n ls => pure (.c (symbol n) (← IO.ofExcept (ls.mapM encLevel)))
    | .app a b => pure (.a (← go a) (← go b))
    | .forallE n t b k => pure (.p (symbol n) (← go t) (← go b) (kindCode k))
    | .lam n t b k => pure (.l (symbol n) (← go t) (← go b) (kindCode k))
    | .letE n t v b d => pure (.e (symbol n) (← go t) (← go v) (← go b) d)
    | .lit (.natVal i) => pure (.n i)
    | .lit (.strVal s) => pure (.t s)
    | .proj n i o => pure (.j (symbol n) i (← go o))
    | .mdata _ a => return ← go a
    | _ => throw <| IO.userError "Unexpected free or metavariable"
  let id := (← get).size
  let line := (← f.getLine).trimAscii.toString
  unless line == (toJson row).compress do
    throw <| IO.userError s!"Reference mismatch at node {id}"
  modify (·.insert e id)
  return id

run_cmd do
  if (← getEnv).contains `EPI.I_II.simultaneous_explicit then throwError "Unexpected import"
  let parts := #[
    `EPI.Incidence.Coble.AlgebraicGerm.EqualRay.partI_minimum,
    `EPI.Incidence.Coble.AlgebraicGerm.EqualRay.partI_exists,
    `EPI.I_II.Explicit.Smoothing.partI_pair,
    `EPI.I_II.Explicit.partII_gluing,
    `BiranII.Transport.theoremB093,
    `EPI.I_II.Explicit.partII_simultaneous]
  Elab.Command.liftCoreM do
    let mut rev := #[]
    for n in parts.reverse do
      let ci ← getConstInfo n
      let t := ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map (fun _ => Level.zero))
      rev := rev.push (← EPI.I_II.Expand.inlineType t)
    let mut t := rev[0]!
    for v in rev.extract 1 rev.size do
      t := mkApp2 (mkConst ``And) v t
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    let f ← IO.FS.Handle.mk (dir / ".." / "Comparator" / "I_II" / "statement.jsonl") .read
    let (id,_) ← (verifyRow f t).run {}
    unless (← f.getLine).isEmpty do throwError "Unexpected extra reference data"
    IO.println s!"PASS {id+1} reference nodes from six statements"

end EPI.I_II.ReferenceData
