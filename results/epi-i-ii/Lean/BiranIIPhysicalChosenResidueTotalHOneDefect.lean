import BiranIIPhysicalCornerLocalContinuationChosenLiftSchema
import BiranIINativeChosenResidueTotalHOneDefect
import BiranIIOriginalPhysicalFamilyOwnChartFields
import BiranIIOriginalSecondSelectedCentralFixedResidueHOneDimension
import BiranIIOriginalSecondSelectedStrictOldHOneRankAllLabels
import BiranIIOriginalSecondSelectedCentralVerticalPrescribedPZeroHOne
import BiranIIOriginalSecondWholeWeightedKCofinal
import EPIActualNativeFrameTransport
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Exact original local chosen physical H¹ total defect, using the
already checked native central F1, the complete actual old ALL-label
rank identity and the actual per-i prescribed P₀ H¹ of precisely the
same central component. No use of the large D proof or auxiliary
Bsel comparison, no re-selection of alpha/vE, and no new hypothesis.
Original explicit finite H¹(D₀) retained. No H² or Terminal3 claim. -/
namespace BiranII.PhysicalChosenResidueTotalHOneDefect
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeFiniteUnionComponentCohomology
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.OriginalCentralOldHOneRankAllLabels BiranII.OriginalSelectedComponentPrescribedPZeroHOne
open BiranII.NativeGroundLineCohomologyComparison BiranII.OriginalCentralHOneDimensionResult
open BiranII.NativeChosenResidueTotalHOneDefect
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
attribute [local instance] nativeClosedIdealActualGround
def ChosenBaseHOneFinite (k : Type u) [Field k] {Y : Scheme.{u}}
    (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules) : Prop :=
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  Module.Finite k (Cohomology D₀ 1)

def ChosenPhysicalNativeHOneTotalDefect
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (Mcentral : X.Modules) (p : ι → (Spec (CommRingCat.of k) ⟶ Y)) (D₀ : Y.Modules)
    (nV : ι → ℕ) {Marks : ι → Type w'} (FOwn : ∀ i, Finset (Marks i))
    (hWeight : ∀ i, Marks i → ℕ) (P₀ : ∀ i, Marks i → k × k) : Prop :=
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let Kbase : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ nV i
  let Gamma (i : ι) : ℕ := Module.finrank k
    (BiranII.Targets k (fun a : FOwn i => hWeight i a.val) ⧸
      LinearMap.range (BiranII.atSites (fun a : FOwn i => hWeight i a.val)
        (fun a : FOwn i => P₀ i a.val) (nV i+1)))
  Module.Finite k (Cohomology Mcentral 1) ∧
    Module.finrank k (Cohomology Mcentral 1) +
      Module.finrank k (LinearMap.range (nativeSelectedClosedLineDifference k I J Mcentral)) +
      Module.finrank k (LinearMap.range
        (nativeActualGroundSectionsMap k (nativePushPullLineUnit Kbase.subschemeι D₀))) =
    (∑ i, (nV i + 1)) + Module.finrank k (Cohomology D₀ 1) +
      BiranII.jetLength nV + ∑ i, Gamma i

/-- Use the proved native rank-sum identity with each actual central
vertical component itself. Its ground comparison is literally reflexive;
no new Bsel, scheme isomorphism, point or corner data. -/
private theorem sameNativeChosenDefect
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (Mcentral : X.Modules) (p : ι → (Spec (CommRingCat.of k) ⟶ Y)) (D₀ : Y.Modules)
    (nV : ι → ℕ) {Marks : ι → Type w'} (FOwn : ∀ i, Finset (Marks i))
    (hWeight : ∀ i, Marks i → ℕ) (P₀ : ∀ i, Marks i → k × k)
    (hF1 : CentralHOneDimensionResult k rX I J Mcentral nV)
    (hOld : SelectedOldHOneRankAllLabels k (I.subschemeι ≫ rX) π
      ((Scheme.Modules.pullback I.subschemeι).obj Mcentral) p D₀ nV)
    (hGamma : ∀ i, SelectedVerticalPZeroHOneDimension k ((J i).subschemeι ≫ rX)
      ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral)
      (FOwn i) (P₀ i) (hWeight i) (nV i)) :
    ChosenPhysicalNativeHOneTotalDefect k rX π I J Mcentral p D₀ nV FOwn hWeight P₀ := by
  have hC : ∀ i, GroundLineCohomologyComparison k ((J i).subschemeι ≫ rX)
      ((J i).subschemeι ≫ rX)
      ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral)
      ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral) := by
    intro i d
    let _ : (J i).subscheme.Over (Spec (CommRingCat.of k)) := ⟨(J i).subschemeι ≫ rX⟩
    exact ⟨LinearEquiv.refl k (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral) d)⟩
  exact actual_native_same_chosen_residue_HOne_total_defect k rX π I J Mcentral p D₀
    nV FOwn hWeight P₀ (fun i => (J i).subscheme) (fun i => (J i).subschemeι ≫ rX)
    (fun i => (Scheme.Modules.pullback (J i).subschemeι).obj Mcentral)
    hF1 hOld hC hGamma

private theorem weakExists.{v} {T : Sort v} {P Q : T → Prop}
    (h : ∃ x, P x ∧ Q x) : ∃ x, P x := by
  obtain ⟨x,hP,_⟩ := h
  exact ⟨x,hP⟩

end

open Lean Lean.Meta Lean.Elab Command
open BiranII.PhysicalCornerLocalContinuationSchema
open BiranII.PhysicalCornerLocalContinuationChosenLiftSchema
set_option autoImplicit false

private def look (xs : Array Expr) (overrides : Array (Name × Expr)) (n : Name) : MetaM Expr := do
  let n := n.eraseMacroScopes
  if let some q := overrides.find? (fun q => q.1 == n) then return q.2
  match n with
  | `R => inferType (← physicalLocalLookup xs `t)
  | `r => mkAppM ``CommRingCat.Hom.hom #[← physicalLocalLookup xs `r]
  | `coords0 => physicalLocalLookup xs `coord
  | `hKer0 => physicalLocalLookup xs `hKer
  | `hEtale0 => physicalLocalLookup xs `hCoord
  | `hEtale => physicalLocalLookup xs `hCoord
  | m => physicalLocalLookup xs m

private def andTyped (ty proof : Expr) : MetaM ((Expr × Expr) × (Expr × Expr)) := do
  let t ← whnf ty
  unless t.isAppOfArity ``And 2 do throwError "Expected exact actual conjunction"
  let a := t.getAppArgs
  return ((a[0]!,mkAppN (mkConst ``And.left) #[a[0]!,a[1]!,proof]),
    (a[1]!,mkAppN (mkConst ``And.right) #[a[0]!,a[1]!,proof]))

private def andParts (p : Expr) : MetaM (Expr × Expr) := do
  let (a,b) ← andTyped (← inferType p) p
  return (a.2,b.2)

private def weakGraph (h : Expr) : MetaM Expr := do
  let .forallE n d _ bi := (← inferType h) | throwError "Expected original strong graph"
  withLocalDecl n bi d fun a => do
    let ha := mkApp h a
    let t ← whnf (← inferType ha)
    unless t.isAppOfArity ``Exists 2 do throwError "Expected original graph witness"
    let es := t.getAppArgs
    let .lam m dom body mbi := es[1]!.consumeMData | throwError "Expected graph witness predicate"
    let v := body.consumeMData
    unless v.isAppOfArity ``And 2 do throwError "Expected original graph conjunction"
    let ab := v.getAppArgs
    let P := Expr.lam m dom ab[0]! mbi
    let Q := Expr.lam m dom ab[1]! mbi
    let proof := mkAppN (mkConst ``weakExists t.getAppFn.constLevels!) #[es[0]!,P,Q,ha]
    mkLambdaFVars #[a] proof

private def coordinateWitnesses (xs : Array Expr) (dom : Expr) : MetaM Expr := do
  forallTelescopeReducing dom fun is raw => do
    let t ← whnf raw
    unless is.size == 1 && t.isAppOfArity ``Exists 2 do
      throwError "Expected original coordinate existence per label"
    let a := t.getAppArgs
    let i := is[0]!
    let c := mkApp (← physicalLocalLookup xs `coord) i
    let p ← whnf (a[1]!.beta #[c])
    unless p.isAppOfArity ``And 2 do throwError "Expected original coordinate kernel/etale pair"
    let pp := p.getAppArgs
    let hk := mkApp (← physicalLocalLookup xs `hKer) i
    let he := mkApp (← physicalLocalLookup xs `hCoord) i
    let hp := mkAppN (mkConst ``And.intro) #[pp[0]!,pp[1]!,hk,he]
    let proof := mkAppN (mkConst ``Exists.intro t.getAppFn.constLevels!) #[a[0]!,a[1]!,c,hp]
    mkLambdaFVars is proof

private def allSelected (xs : Array Expr) : MetaM Expr := do
  let sv ← physicalLocalLookup xs `sV
  let d ← sv.fvarId!.getDecl
  let some oldValue := d.value? true | throwError "Expected exact original selected vertical univ let"
  let u := oldValue.consumeMData
  unless u.isAppOfArity ``Finset.univ 2 do
    throwError "Original physical selected vertical roster is not its literal univ"
  let args := u.getAppArgs
  withLocalDeclD `i args[0]! fun i => do
    let p := mkAppN (mkConst ``Finset.mem_univ u.getAppFn.constLevels!) #[args[0]!,args[1]!,i]
    mkLambdaFVars #[i] p

/-- Only the contiguous original explicit outer forall arguments:
    the long native let telescope is never re-elaborated as syntax.
    Tail actual proof operands below are fixed by each already checked
    original provider. -/
private def outerApp (nm : Name) (xs : Array Expr)
    (overrides : Array (Name × Expr) := #[]) : MetaM Expr := do
  let ci ← getConstInfo nm
  let con := mkConst nm (ci.levelParams.map Level.param)
  let mut t ← inferType con
  let mut args : Array Expr := #[]
  while t.consumeMData.isForall do
    let .forallE n dom body bi := t.consumeMData | throwError "Expected actual outer forall"
    let arg ←
      if n.eraseMacroScopes == `hCoordinates then coordinateWitnesses xs dom
      else if bi == .instImplicit then synthInstance dom
      else look xs overrides n
    args := args.push arg
    t := body.instantiate1 arg
  return mkAppN con args

/-- Discharge original old rank on the selected actual strict surface.
    The all-label identity is already kernel-checked independently. -/
private def oldRankOnSameCentral (xs : Array Expr) (hWeak hBase hAll : Expr) : MetaM Expr := do
  let a ← outerApp
    ``BiranII.OriginalSecondSelectedStrictOldHOneRankAllLabels.actual_original_second_selected_strict_old_HOne_rank_all_labels
    xs #[ (`hEta,← physicalLocalLookup xs `hCoord),(`hBase,hBase),(`hAll,hAll)]
  return mkAppN a #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hForeign,hWeak,← physicalLocalLookup xs `α,← physicalLocalLookup xs `hα]

/-- Restrict the original sigma-label field hAxes or hReg to its own
    exact branch. No new choices: use the original Sigma.mk on the
    original roster type and same label, never a reindexed copy. -/
private def restrictSigma (xs : Array Expr) (i h : Expr) : MetaM Expr := do
  let ft := (← inferType (← physicalLocalLookup xs `sH)).consumeMData
  unless ft.isAppOfArity ``Finset 1 do throwError "Expected original sigma label finset"
  let sig := ft.getAppArgs[0]!.consumeMData
  unless sig.isAppOfArity ``Sigma 2 do throwError "Expected exact original dependent sigma roster"
  let pt ← inferType (mkApp (← physicalLocalLookup xs `P) i)
  let .forallE _ dom _ _ := pt.consumeMData | throwError "Expected original selected marked branch"
  withLocalDeclD `mm dom fun a => do
    let aa := sig.getAppArgs
    let mark := mkAppN (mkConst ``Sigma.mk sig.getAppFn.constLevels!) #[aa[0]!,aa[1]!,i,a]
    mkLambdaFVars #[a] (mkApp h mark)

/-- The already proved original per-i prescribed P₀ H¹ identity.
    Every operand is from the same chosen original physical context:
    actual selected mark fields, fixed alpha/vE_i/hvE_i, same P/P₀,
    FOwn and the original physical motion's second rank equality. -/
private def gammaOnSameCentral (xs : Array Expr) (vE hvE hAll hFrame hGraph hReg hCut : Expr) : MetaM Expr := do
  withLocalDeclD `i (← physicalLocalLookup xs `ι) fun i => do
    let axes ← restrictSigma xs i (← physicalLocalLookup xs `hAxes)
    let reg ← restrictSigma xs i hReg
    let (_,hMove) ← andParts (mkApp (← physicalLocalLookup xs `_hNums) i)
    let a ← outerApp
      ``BiranII.OriginalSecondSelectedCentralVerticalPrescribedPZeroHOne.actual_original_selected_central_vertical_prescribed_PZero_HOne
      xs #[ (`i,i),(`hProperFirst,← physicalLocalLookup xs `hProper),
        (`hs,← physicalLocalLookup xs `hPointE),(`s,← physicalLocalLookup xs `sH),
        (`weight,← physicalLocalLookup xs `nH),(`weightV,← physicalLocalLookup xs `nV),
        (`hi,mkApp hAll i),(`coord,mkApp (← physicalLocalLookup xs `coord) i),
        (`hKer,mkApp (← physicalLocalLookup xs `hKer) i),
        (`hEtale,mkApp (← physicalLocalLookup xs `hCoord) i),(`hAxes,axes)]
    let a := mkAppN a #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
      ← physicalLocalLookup xs `hForeign,reg,hCut,hGraph,
      ← physicalLocalLookup xs `α,← physicalLocalLookup xs `hOpen,
      ← physicalLocalLookup xs `hFlat,mkApp vE i,mkApp hvE i,
      ← physicalLocalLookup xs `hα,← physicalLocalLookup xs `hPoint,hFrame,hMove]
    mkLambdaFVars #[i] a

private def baseOverrides (xs : Array Expr) : MetaM (Array (Name × Expr)) := do
  return #[(`X,← physicalLocalLookup xs `Zk),(`rX,← physicalLocalLookup xs `rZ),
    (`I,← physicalLocalLookup xs `Isel),(`J,← physicalLocalLookup xs `Jsel)]

private def actualChosenProof (xs : Array Expr) (vE hvE hBase : Expr) : MetaM Expr := do
  let hAll ← allSelected xs
  let chart ← outerApp ``BiranII.OriginalPhysicalFamilyOwnChartFields.actual_original_physical_family_own_chart_fields xs
  let chart := mkAppN chart #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hEach]
  let (hGraph,hRegCut) ← andParts chart
  let (hReg,hCut) ← andParts hRegCut
  let hWeak ← weakGraph hGraph
  let f ← outerApp
    ``BiranII.OriginalSecondSelectedCentralFixedResidueHOneDimension.actual_original_second_selected_central_HOne_dimension_on_residue
    xs #[(`hPoint,← physicalLocalLookup xs `hPointE),(`hAll,hAll),(`hBase,hBase)]
  let hF1 := mkAppN f #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hForeign,hGraph,hReg,hCut,← physicalLocalLookup xs `α,
    ← physicalLocalLookup xs `hα,← physicalLocalLookup xs `hPoint]
  let hOld ← oldRankOnSameCentral xs hWeak hBase hAll
  let frames ← outerApp ``BiranII.OriginalSecondWholeWeightedKCofinal.actual_original_second_whole_weighted_K_line_cofinal xs
  let hN := mkAppN frames #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hForeign,hWeak]
  let hFrame ← mkAppM ``EPI.ActualNativeFrameTransport.pullback_hasNativeCofinalFrames
    #[← physicalLocalLookup xs `a,← physicalLocalLookup xs `N₀,hN]
  let hGamma ← gammaOnSameCentral xs vE hvE hAll hFrame hGraph hReg hCut
  let over ← baseOverrides xs
  outerApp ``sameNativeChosenDefect xs
    (over ++ #[(`hF1,hF1),(`hOld,hOld),(`hGamma,hGamma)])

set_option maxRecDepth 4096 in
run_cmd do
  let schema := ``BiranII.PhysicalCornerLocalContinuationChosenLiftSchema.actual_physical_corner_local_continuation_chosen_lift_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact checked chosen original continuation statement"
  let statement ← IO.mkRef (none : Option Expr)
  let proof ← liftTermElabM <| withExactChosenPhysicalContinuation fun xs _ vE hvE hSelected _raw => do
    let hb ← outerApp ``ChosenBaseHOneFinite xs
    withLocalDeclD `hBase hb fun hBase => do
      let t ← outerApp ``ChosenPhysicalNativeHOneTotalDefect xs (← baseOverrides xs)
      let all := xs ++ #[vE,hvE,hSelected,hBase]
      let ty ← mkForallFVars all t (generalizeNondepLet := false)
      statement.set (some ty)
      let p ← actualChosenProof xs vE hvE hBase
      let p ← instantiateMVars p
      if p.hasMVar then throwError "Unexpected metavariable in exact same chosen HOne proof"
      mkLambdaFVars all p (generalizeNondepLet := false)
  let some ty ← statement.get | throwError "Missing exact chosen native result statement"
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !proof.hasFVar && !proof.hasLooseBVars && !proof.hasMVar do
    throwError "Exact chosen original HOne total defect proposition/proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalChosenResidueTotalHOneDefect.actual_original_physical_chosen_residue_HOne_total_defect
    levelParams := d.levelParams, type := ty, value := proof })

end BiranII.PhysicalChosenResidueTotalHOneDefect
