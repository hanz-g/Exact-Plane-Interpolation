import BiranIIPhysicalCornerLocalContinuationSchema
import BiranIIOriginalPhysicalFamilyOwnChartFields
import BiranIINativePhysicalSelectedDirectionFields
import BiranIIOriginalSecondSelectedCentralFixedCornerTransport
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! With the selected family fixed, combine the graph, power and cut conditions with the
directional and rank conditions. -/
namespace BiranII.PhysicalCornerLocalContinuation
open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
set_option autoImplicit false

private def ringArg (xs : Array Expr) : MetaM Expr := do
  inferType (← physicalLocalLookup xs `t)

private def ringHomArg (xs : Array Expr) : MetaM Expr := do
  mkAppM ``CommRingCat.Hom.hom #[← physicalLocalLookup xs `r]

private def nativeVArg (xs : Array Expr) : MetaM Expr := do
  let ht ← inferType (← physicalLocalLookup xs `hFin)
  unless ht.getAppFn.isConstOf ``Module.Finite do
    throwError "Expected actual old global native finite module"
  pure ht.getAppArgs[1]!

private def remapOuter (mode : Nat) (xs : Array Expr) (n : Name) : MetaM Expr := do
  if mode == 1 then
    match n.eraseMacroScopes with
    | `V => nativeVArg xs
    | `J => physicalLocalLookup xs `Marks
    | `F => physicalLocalLookup xs `FOwn
    | `n => physicalLocalLookup xs `hWeight
    | `d => physicalLocalLookup xs `nV
    | `r => physicalLocalLookup xs `rFixed
    | `hInj => physicalLocalLookup xs `_hInj
    | `hCount => physicalLocalLookup xs `_hCount
    | `hCodim => physicalLocalLookup xs `_hCodim
    | `hNums => physicalLocalLookup xs `_hNums
    | `hBest => physicalLocalLookup xs `_hBest
    | m => physicalLocalLookup xs m
  else
    match n.eraseMacroScopes with
    | `R => ringArg xs
    | `r => ringHomArg xs
    | `hPoint => physicalLocalLookup xs `hPointE
    | `coords0 => physicalLocalLookup xs `coord
    | `hKer0 => physicalLocalLookup xs `hKer
    | `hEtale0 => physicalLocalLookup xs `hCoord
    | m => physicalLocalLookup xs m

private def liftedLevels (ci : ConstantInfo) (mode : Nat) (xs : Array Expr) : MetaM (List Level) := do
  if mode == 1 then
    ci.levelParams.mapM fun n => do
      match n with
      | `u => pure (Level.param `u)
      | `v => pure (Level.param `w)
      | `w => pure (Level.param `w')
      | `z => getDecLevel (← nativeVArg xs)
      | _ => throwError "Unexpected universe in checked directional field theorem"
  else
    pure (ci.levelParams.map Level.param)

private def outerApp (nm : Name) (mode : Nat) (xs : Array Expr) : MetaM Expr := do
  let ci ← getConstInfo nm
  let levels ← liftedLevels ci mode xs
  let const := mkConst nm levels
  let raw ← inferType const
  let mut ty := raw
  let mut args : Array Expr := #[]
  while ty.consumeMData.isForall do
    let .forallE n dom body bi := ty.consumeMData
      | throwError "Expected outer actual forall"
    let arg ← if bi == .instImplicit then synthInstance dom else remapOuter mode xs n
    args := args.push arg
    ty := body.instantiate1 arg
  pure (mkAppN const args)

/-- Read only actual conjunction proof projections, after the small
checked field theorem has had its exact parameters supplied. -/
private def physicalAndParts (p : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnf (← inferType p)
  unless ty.getAppFn.isConstOf ``And do
    throwError "Expected checked actual field conjunction"
  let a := ty.getAppArgs[0]!
  let b := ty.getAppArgs[1]!
  pure (mkAppN (mkConst ``And.left) #[a,b,p],mkAppN (mkConst ``And.right) #[a,b,p])

run_cmd do
  let schema := ``BiranII.PhysicalCornerLocalContinuationSchema.actual_physical_corner_local_continuation_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact checked local continuation schema"
  let proof ← liftTermElabM <| withExactPhysicalContinuation fun xs _ => do
    let chartName := ``BiranII.OriginalPhysicalFamilyOwnChartFields.actual_original_physical_family_own_chart_fields
    let chart ← outerApp chartName 0 xs
    let chart := mkAppN chart #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
      ← physicalLocalLookup xs `hEach]
    let (hGraph,hRegCut) ← physicalAndParts chart
    let (hReg,hCut) ← physicalAndParts hRegCut
    let numName := ``BiranII.NativePhysicalSelectedDirectionFields.actual_physical_selected_direction_fields
    let nums ← outerApp numName 1 xs
    let (_,hCountAnd) ← physicalAndParts nums
    let (hCount,hWAnd) ← physicalAndParts hCountAnd
    let (hW,hBestAnd) ← physicalAndParts hWAnd
    let (hBest,hNums) ← physicalAndParts hBestAnd
    let (c₀,hC0) ← forallTelescopeReducing (← inferType hW) fun is result => do
      unless is.size == 1 && result.getAppFn.isConstOf ``Eq do
        throwError "Expected exact actual per-label trace codimension equality"
      let rhs := result.getAppArgs[2]!
      let c₀ ← mkLambdaFVars is rhs
      let hC0 ← mkLambdaFVars is (← mkEqRefl rhs)
      pure (c₀,hC0)
    let nm := ``BiranII.OriginalSecondSelectedCentralFixedCornerTransport.actual_original_second_selected_central_fixed_corner_transport
    let app ← outerApp nm 0 xs
    let fields := #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
      ← physicalLocalLookup xs `hForeign,hGraph,hReg,hCut,
      ← physicalLocalLookup xs `α,← physicalLocalLookup xs `hα,← physicalLocalLookup xs `hPoint,
      ← physicalLocalLookup xs `hOpen,← physicalLocalLookup xs `hFlat,← physicalLocalLookup xs `hFin,
      ← physicalLocalLookup xs `rOld,← physicalLocalLookup xs `ePold,← physicalLocalLookup xs `eRold,
      ← physicalLocalLookup xs `eTraceOld,← physicalLocalLookup xs `hGeomOld,c₀,hW,hBest,hCount,hC0,hNums,
      ← physicalLocalLookup xs `hAll]
    let term ← instantiateMVars (mkAppN app fields)
    if term.hasMVar then throwError "Open metavariable in actual local physical continuation"
    mkLambdaFVars xs term (generalizeNondepLet := false)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalCornerLocalContinuation.actual_physical_corner_local_continuation
    levelParams := d.levelParams
    type := d.value
    value := proof })
end BiranII.PhysicalCornerLocalContinuation
