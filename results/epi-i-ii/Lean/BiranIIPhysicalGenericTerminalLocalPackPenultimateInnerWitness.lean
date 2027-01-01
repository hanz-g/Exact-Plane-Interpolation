import BiranIIPhysicalGenericTerminalLocalPackPenultimateInnerWitnessType
import BiranIIPhysicalGenericTerminalLocalPackLastInnerWitness

/-! Direct kernel proof of one literal existential, the actual rB in the original inner-centre
roster. Use the already stored proposition and the already checked actual Mlocal continuation;
do not instantiate a global MetaM context or reabstract the original geometry. The theorem type
is the raw proposition constant, not its gigantic expanded value. The kernel verifies this exact
proposition by definitional equality. -/
namespace BiranII.PhysicalGenericTerminalNamedRawOneWitness
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private def rawBound (ctx : Array (Name × Bool)) (n : Name) : CoreM Expr := do
  for i in [:ctx.size] do
    if ctx[ctx.size-1-i]!.1.eraseMacroScopes == n.eraseMacroScopes then
      return .bvar i
  throwError "Missing original stored bound witness {n}"

private partial def rawOneWitness (t : Expr) (ctx : Array (Name × Bool))
    (witness next : Name) (lv : List Level) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let out ← rawOneWitness b (ctx.push (n,true)) witness next lv
    pure (.lam n ty out bi)
  | .letE n ty v b nd =>
    let out ← rawOneWitness b (ctx.push (n,false)) witness next lv
    pure (.letE n ty v out nd)
  | t =>
    let .const n us := t.getAppFn
      | throwError "Expected exactly one stored original existential"
    unless n == ``Exists do
      throwError "Expected exactly one stored original existential"
    let aa := t.getAppArgs
    let x ← rawBound ctx witness
    let mut args : Array Expr := #[]
    for j in [:ctx.size] do
      if ctx[j]!.2 then
        args := args.push (.bvar (ctx.size-1-j))
    let h := mkAppN (mkConst next lv) args
    pure (mkAppN (mkConst ``Exists.intro us) #[aa[0]!,aa[1]!,x,h])

def emitRawOneWitness (name raw witness next : Name) : CommandElabM Unit := do
  let .defnInfo d ← getConstInfo raw
    | throwError "Expected the checked raw original suffix proposition"
  let q ← getConstInfo next
  unless d.levelParams == q.levelParams do
    throwError "Original witness/tail universe mismatch"
  let proof ← liftCoreM <| rawOneWitness d.value #[] witness next
    (q.levelParams.map Level.param)
  liftCoreM <| addDecl (.thmDecl {
    name := name
    levelParams := d.levelParams
    type := mkConst raw (d.levelParams.map Level.param)
    value := proof })

end BiranII.PhysicalGenericTerminalNamedRawOneWitness

namespace BiranII.PhysicalGenericTerminalLocalPackPenultimateInnerWitness
open Lean Lean.Elab Lean.Elab.Command
open BiranII.PhysicalGenericTerminalNamedRawOneWitness
run_cmd do
  emitRawOneWitness
    `BiranII.PhysicalGenericTerminalLocalPackPenultimateInnerWitness.actual_terminal_pack_penultimate_inner_witness
    ``BiranII.PhysicalGenericTerminalLocalPackPenultimateInnerWitnessType.actual_terminal_raw_penultimate_inner_witness_type
    `rB
    ``BiranII.PhysicalGenericTerminalLocalPackLastInnerWitness.actual_terminal_pack_last_inner_witness
end BiranII.PhysicalGenericTerminalLocalPackPenultimateInnerWitness
