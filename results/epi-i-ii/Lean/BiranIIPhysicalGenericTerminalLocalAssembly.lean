import BiranIIPhysicalGenericTerminalLocalFormalResult
import BiranIIPhysicalGenericTerminalLocalPack

/-! Use the constructors of the formal result to apply the local argument, retaining the
dependent let bindings. -/
namespace BiranII.PhysicalGenericTerminalLocal
open Lean Lean.Elab Lean.Elab.Command
set_option autoImplicit false

private def liftArgs (args : Array Expr) (n : Nat) : Array Expr :=
  args.map (fun e => e.liftLooseBVars 0 n)

private partial def rawEliminateFormal (g target p : Expr) (args : Array Expr)
    (nw nf : Nat) (next : Name) (lv : List Level) : CoreM Expr := do
  match g.consumeMData with
  | .letE k ty v b nd =>
    let out ← rawEliminateFormal b (target.liftLooseBVars 0 1)
      (p.liftLooseBVars 0 1) (liftArgs args 1) nw nf next lv
    pure (.letE k ty v out nd)
  | g =>
    if g.getAppFn.isConstOf ``Exists then
      unless nw < 2 do throwError "Unexpected original formal witness"
      let .const _ us := g.getAppFn
        | throwError "Expected actual formal existential universe"
      let aa := g.getAppArgs
      let .lam k ty body bi := aa[1]!.consumeMData
        | throwError "Expected actual formal existential binder"
      let out ← rawEliminateFormal (body.liftLooseBVars 0 1)
        (target.liftLooseBVars 0 2) (.bvar 0) ((liftArgs args 2).push (.bvar 1))
        (nw+1) nf next lv
      let branch := .lam k ty (.lam `actualFormalRest body out .default) bi
      pure (mkAppN (mkConst ``Exists.elim us) #[aa[0]!,aa[1]!,target,p,branch])
    else if nf < 7 then
      unless g.getAppFn.isConstOf ``And do
        throwError "Expected actual formal field conjunction"
      let aa := g.getAppArgs
      let hl := mkAppN (mkConst ``And.left) #[aa[0]!,aa[1]!,p]
      let hr := mkAppN (mkConst ``And.right) #[aa[0]!,aa[1]!,p]
      let out ← rawEliminateFormal (aa[1]!.liftLooseBVars 0 2)
        (target.liftLooseBVars 0 2) (.bvar 0) ((liftArgs args 2).push (.bvar 1))
        nw (nf+1) next lv
      pure (.letE `actualFormalField aa[0]! hl
        (.letE `actualFormalRest (aa[1]!.liftLooseBVars 0 1)
          (hr.liftLooseBVars 0 1) out false) false)
    else
      unless nw == 2 do throwError "Missing actual formal witnesses"
      pure (mkAppN (mkConst next lv) (args.push p))

/-- Read the two exact named types on their common original local
telescope. The formal-result schema was produced from the local type
itself, so this traverses exactly its initial binders, not a new
geometric context. -/
private partial def rawLocalAssembly (t g : Expr) (ctx : Array Bool)
    (formal next : Name) (lv : List Level) : CoreM Expr := do
  match t.consumeMData with
  | .forallE n ty b bi =>
    let .forallE _ _ gb _ := g.consumeMData
      | throwError "Original formal telescope changed"
    let out ← rawLocalAssembly b gb (ctx.push true) formal next lv
    pure (.lam n ty out bi)
  | .letE n ty v b nd =>
    let .letE _ _ _ gb _ := g.consumeMData
      | throwError "Original formal local definitions changed"
    let out ← rawLocalAssembly b gb (ctx.push false) formal next lv
    pure (.letE n ty v out nd)
  | t =>
    let mut args : Array Expr := #[]
    for j in [:ctx.size] do
      if ctx[j]! then
        args := args.push (.bvar (ctx.size-1-j))
    let hFormal := mkAppN (mkConst formal lv) args
    let out ← rawEliminateFormal (g.liftLooseBVars 0 1)
      (t.liftLooseBVars 0 1) (.bvar 0) (liftArgs args 1) 0 0 next lv
    pure (.letE `actualLocalFormalResult g hFormal out false)

run_cmd do
  let raw := ``BiranII.PhysicalGenericTerminalLocalAssemblyType.actual_terminal_raw_local_assembly_type
  let formal := ``BiranII.PhysicalGenericTerminalLocalFormalResult.actual_terminal_local_formal_result
  let next := ``BiranII.PhysicalGenericTerminalLocalPack.actual_physical_generic_terminal_local_pack
  let .defnInfo d ← getConstInfo raw
    | throwError "Expected independent original local-assembly proposition"
  let .defnInfo g ← getConstInfo
    ``BiranII.PhysicalGenericTerminalLocalFormalResultType.actual_terminal_raw_local_formal_result_type
    | throwError "Expected independent actual formal-result proposition"
  let h ← getConstInfo formal
  let q ← getConstInfo next
  unless d.levelParams == g.levelParams && d.levelParams == h.levelParams &&
      d.levelParams == q.levelParams do
    throwError "Original local assembly universes changed"
  let lv := d.levelParams.map Level.param
  let proof ← liftCoreM <| rawLocalAssembly d.value g.value #[] formal next lv
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalGenericTerminalLocal.actual_physical_generic_terminal_local_assembly
    levelParams := d.levelParams
    type := mkConst raw lv
    value := proof })
end BiranII.PhysicalGenericTerminalLocal
