import BiranIIOriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner
import AuditBiranIINativeFixedOrdinaryLayerRosterTransportLiteral
import Lean.Elab.Command

namespace BiranII.OriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner.Literal
set_option autoImplicit false
open Lean Lean.Meta Lean.Elab Lean.Elab.Command

private partial def exactOuterNames (e : Expr) : List Name :=
  match e.consumeMData with
  | .forallE n _ body _ => (if n.isAnonymous then Name.mkSimple "_" else n.eraseMacroScopes) :: exactOuterNames body
  | _ => []

private def exactInnerNames : List Name :=
  [`sV, `S, `X₀, `pX, `X', `V, `U, `W, `D, `qE, `hOwn, `hOther, `G, `pE, `C, `uE, `JC, `K, `jC, `g, `sZero, `F, `fBase, `fCut, `L, `B, `cV, `J2, `τV, `c, `Jv, `I₀, `axis, `hGraph, `hReg, `hCut, `Istrict, `Inv, `JV, `JH, `qV, `fY, `Dline, `Vline, `Ltrue, `N₀, `α, `hα, `hResidue, `hOpen, `hFlat, `fZ, `Zk, `a, `Isel, `Jsel, `Mcentral, `rZ, `overY, `overZ, `Ipre, `upre, `Mpre, `Ei, `Eabs, `ground, `Rold, `baseOld, `PP, `PPlane, `jL, `overOld, `finiteMarks, `fintypeMarks, `FOwn, `coords, `hWeight, `hFin, `rOld, `ePold, `eRold, `eTraceOld, `hGeomOld, `c₀, `finOld, `rFixed, `Wsel, `hcW, `hBest, `Vbase, `eV, `JG, `bV]

private partial def rawPrefixSize (e : Expr) : Nat :=
  match e.consumeMData with
  | .forallE _ _ b _ => rawPrefixSize b + 1
  | .letE _ _ _ b _ => rawPrefixSize b + 1
  | _ => 0

private partial def rawPrefixLetNames (e : Expr) : Array Name :=
  match e.consumeMData with
  | .forallE _ _ b _ => rawPrefixLetNames b
  | .letE n _ _ b _ => #[n] ++ rawPrefixLetNames b
  | _ => #[]

private def exactCornerNames (e : Expr) : MetaM (List Name) := do
  let os := exactOuterNames e
  unless os.getLast? == some `hD₀ do
    throwError "Expected exact original outer derived-corner native telescope"
  let names := os ++ exactInnerNames
  unless names.length == rawPrefixSize e do
    throwError "Unexpected exact original derived-corner raw binder count {rawPrefixSize e} vs {names.length}"
  return names

private def rawCornerLocal (xs : Array Expr) (n : Name) : MetaM Expr := do
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    if d.userName.eraseMacroScopes == n then return x
  throwError "Missing exact original derived-corner operand {n}"

private def rawCornerClass (xs : Array Expr) (n : Name) : MetaM Expr := do
  for x in xs do
    let t ← inferType x
    if t.consumeMData.getAppFn.isConstOf n then return x
  throwError "Missing actual original derived-corner instance {n}"

private def rosterResult (xs : Array Expr) (res : Name) : MetaM Expr := do
  let Ipre ← rawCornerLocal xs `Ipre
  let t ← inferType Ipre
  unless t.consumeMData.getAppFn.isConstOf ``AlgebraicGeometry.Scheme.IdealSheafData do
    throwError "Expected literal original old strict ideal type"
  let X₀ := t.consumeMData.getAppArgs.back!
  let c ← getConstInfo res
  let us := c.levelParams.map fun n => Level.param (if n == `v then `w' else n)
  return mkAppN (mkConst res us) #[
    ← rawCornerLocal xs `k, ← rawCornerClass xs ``Field, ← rawCornerClass xs ``Infinite,
    ← rawCornerLocal xs `Zk, X₀, ← rawCornerLocal xs `overZ, ← rawCornerLocal xs `ι,
    ← rawCornerLocal xs `Isel, ← rawCornerLocal xs `Jsel, ← rawCornerLocal xs `Mcentral,
    Ipre, ← rawCornerLocal xs `overOld, ← rawCornerLocal xs `Mpre,
    ← rawCornerLocal xs `nV, ← rawCornerLocal xs `rFixed, ← rawCornerLocal xs `Wsel,
    ← rawCornerLocal xs `Marks, ← rawCornerLocal xs `FOwn, ← rawCornerLocal xs `coords,
    ← rawCornerLocal xs `hWeight]

-- Only the final right-spine bestCorner in the actual original conclusion
-- is extended; all old local cohomology equations and exact lift binders remain.
private partial def appendCornerRoster (e extra : Expr) : MetaM Expr := do
  match e.consumeMData with
  | .letE n ty val body nd =>
    return .letE n ty val (← appendCornerRoster body extra) nd
  | t =>
    if t.isAppOfArity ``Exists 2 then
      let a := t.getAppArgs
      let .lam n dom b bi := a[1]!.consumeMData
        | throwError "Expected exact original chosen-fibre existential lambda"
      return mkAppN t.getAppFn #[a[0]!, .lam n dom (← appendCornerRoster b extra) bi]
    if t.isAppOfArity ``And 2 then
      let a := t.getAppArgs
      return mkAppN t.getAppFn #[a[0]!, ← appendCornerRoster a[1]! extra]
    unless t.getAppFn.isConstOf ``BiranII.bestCorner do
      throwError "Expected literal original terminal bestCorner unchanged"
    return mkAppN (mkConst ``And) #[t,extra]

private partial def withExactCornerType (ty : Expr) (names : List Name) (keep : Array Expr)
    (res : Name) : MetaM Expr := do
  match ty.consumeMData, names with
  | .forallE _ dom b bi, n :: ns =>
      withLocalDecl n bi dom fun x =>
        withExactCornerType (b.instantiate1 x) ns (keep.push x) res
  | .letE _ dom val b nd, n :: ns =>
      withLetDecl n dom val (fun x =>
        withExactCornerType (b.instantiate1 x) ns (keep.push x) res) (nondep := nd)
  | t, [] =>
      unless t.isAppOfArity ``Exists 2 do
        throwError "Expected actual original chosen lift family"
      let extra ← rosterResult keep res
      let out ← appendCornerRoster t extra
      -- Keep EVERY raw original let, including ones used only by the proof.
      -- The default usedLetOnly=true deleted two original let operands.
      let preserved ← mkForallFVars keep out (usedLetOnly := false) (generalizeNondepLet := false)
      let compact ← mkForallFVars keep out (usedLetOnly := true) (generalizeNondepLet := false)
      let compactNames := rawPrefixLetNames compact
      let omitted := (rawPrefixLetNames preserved).filter fun n => !(compactNames.contains n)
      unless rawPrefixSize preserved == keep.size &&
          rawPrefixSize compact + 2 == rawPrefixSize preserved && omitted.size == 2 do
        throwError "Unexpected raw original let preservation: all {rawPrefixSize preserved}, compact {rawPrefixSize compact}, omitted {omitted}"
      return preserved
  | _, _ => throwError "Unexpected original derived-corner raw binders"

set_option maxRecDepth 4096 in
run_cmd do
  let h ← getConstInfo ``BiranII.OriginalSecondSelectedCentralFixedOuterDerivedCorner.actual_original_second_selected_central_fixed_outer_derived_corner
  let ty ← liftTermElabM do
    let names ← exactCornerNames h.type
    withExactCornerType h.type names #[] ``BiranII.NativeFixedOrdinaryLayerRosterTransport.Literal.LiteralNativeFixedOrdinaryLayerRosterOnActualMaps
  let p := mkConst ``BiranII.OriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner.actual_original_second_selected_central_fixed_outer_ordinary_derived_corner (h.levelParams.map Level.param)
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.OriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner.Literal.literal_actual_original_second_selected_central_fixed_outer_ordinary_derived_corner
    levelParams := h.levelParams, type := ty, value := p })
end BiranII.OriginalSecondSelectedCentralFixedOuterOrdinaryDerivedCorner.Literal
