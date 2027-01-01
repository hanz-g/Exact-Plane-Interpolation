import BiranIIPhysicalGenericTerminalLocalAssemblyType
import BiranIIPhysicalGenericTerminalFormalUpper

/-! Specialize the type of FormalUpper to the local parameters, retaining the dependent let
bindings. -/
namespace BiranII.PhysicalGenericTerminalLocalFormalResultType
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

/-- Count only the original universally bound arguments, not lets. -/
partial def rawForallCount (t : Expr) : Nat :=
  match t.consumeMData with
  | .forallE _ _ b _ => 1 + rawForallCount b
  | .letE _ _ _ b _ => rawForallCount b
  | _ => 0

/-- Passing from 21 witnesses and 34 conjuncts to 25 and 39 adds nine arguments. The local
continuation takes hCorner as one further argument. -/
def rawFormalArgs (ctx : Array Bool) (n : Nat) : CoreM (Array Expr) := do
  let mut args : Array Expr := #[]
  for j in [:ctx.size] do
    if ctx[j]! then
      args := args.push (.bvar (ctx.size-1-j))
  unless args.size == n + 10 do
    throwError "Original local and formal prefix arities changed"
  pure (args.extract 0 n)

/-- Instantiate only the universally bound prefix. Keep every
original definitional let, lifting the stored arguments through it. -/
private partial def rawInstantiateFormal (t : Expr) (args : Array Expr)
    (i : Nat) : CoreM Expr := do
  if i == args.size then return t
  match t.consumeMData with
  | .forallE _ _ b _ =>
    rawInstantiateFormal (b.instantiate1 args[i]!) args (i+1)
  | .letE n ty v b nd =>
    let out ← rawInstantiateFormal b (args.map (fun x => x.liftLooseBVars 0 1)) i
    pure (.letE n ty v out nd)
  | _ => throwError "Original formal prefix exhausted early"

private partial def rawFormalResultType (t : Expr) (ctx : Array Bool)
    (formalType : Expr) (n : Nat) : CoreM Expr := do
  match t.consumeMData with
  | .forallE k ty b bi =>
    let out ← rawFormalResultType b (ctx.push true) formalType n
    pure (.forallE k ty out bi)
  | .letE k ty v b nd =>
    let out ← rawFormalResultType b (ctx.push false) formalType n
    pure (.letE k ty v out nd)
  | _ =>
    let args ← rawFormalArgs ctx n
    rawInstantiateFormal formalType args 0

run_cmd do
  let .defnInfo d ← getConstInfo
    ``BiranII.PhysicalGenericTerminalLocalAssemblyType.actual_terminal_raw_local_assembly_type
    | throwError "Expected independently checked original local type"
  let h ← getConstInfo
    ``BiranII.PhysicalGenericTerminalFormal.actual_physical_generic_terminal_same_branch_upper
  unless d.levelParams == h.levelParams do
    throwError "Original formal universes changed"
  let p ← liftCoreM <| rawFormalResultType d.value #[] h.type (rawForallCount h.type)
  liftCoreM <| addDecl (.defnDecl {
    name := `BiranII.PhysicalGenericTerminalLocalFormalResultType.actual_terminal_raw_local_formal_result_type
    levelParams := d.levelParams
    type := mkSort Level.zero
    value := p
    hints := .abbrev
    safety := .safe })
end BiranII.PhysicalGenericTerminalLocalFormalResultType
