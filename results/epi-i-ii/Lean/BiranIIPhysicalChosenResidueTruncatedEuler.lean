import BiranIIPhysicalChosenResidueTotalHOneDefect
import BiranIIOriginalSecondSelectedStrictOldHZeroRankAllLabels
import BiranIIOriginalSecondSelectedCentralVerticalPrescribedPZeroHZeroRank
import BiranIIOriginalSecondSelectedCentralFixedResidueFramed
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The Euler characteristic truncated to degrees zero and one on the selected central scheme. The H¹ calculation uses α and vE. Rank-nullity in H⁰ uses Θ and the single closed evaluation. The correction uses the horizontal marks sH. Higher vanishing and generic-fibre semicontinuity are separate. -/
namespace BiranII.PhysicalChosenResidueTruncatedEuler
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeSelectedClosedLineLinearEqualizer BiranII.NativeFiniteUnionComponentCohomology
open BiranII.NativeClosedLineDiagram BiranII.NativePushforwardGlobalSectionsCokernel
open BiranII.OriginalCentralOldHZeroRankAllLabels BiranII.OriginalSelectedComponentPrescribedPZeroHZeroRank
open BiranII.PhysicalChosenResidueTotalHOneDefect BiranII.SelectedClosedLineEqualizerCore
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
attribute [local instance] nativeClosedIdealActualGround

def ChosenPhysicalTruncatedEuler
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    (Mcentral : X.Modules) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  Module.Finite k (Cohomology Mcentral 0) ∧
    Module.Finite k (Cohomology Mcentral 1) ∧
    (Module.finrank k (Cohomology Mcentral 0) : ℤ) -
        (Module.finrank k (Cohomology Mcentral 1) : ℤ) =
      (Module.finrank k (Cohomology D₀ 0) : ℤ) -
        (Module.finrank k (Cohomology D₀ 1) : ℤ) -
        (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ)


/- Exact previously prepared finite sigma partition, using the pinned
   current Finset.sum_coe_sort argument order. -/
private theorem selectedSigmaJetLengthPartition
    {ι : Type w} [Fintype ι] {η : ι → Type w'} [∀ i, Fintype (η i)]
    [DecidableEq (Σ i, η i)] (s : Finset (Σ i, η i)) (n : (Σ i, η i) → ℕ) :
    let FOwn (i : ι) : Finset (η i) :=
      Finset.univ.filter (fun a => (⟨i,a⟩ : Σ j, η j) ∈ s)
    (∑ i, BiranII.jetLength (fun a : FOwn i => n ⟨i,a.val⟩)) =
      ∑ a ∈ s, BiranII.tri (n a) := by
  intro FOwn
  have hS : (Finset.univ : Finset ι).sigma FOwn = s := by
    ext a
    rcases a with ⟨i,a⟩
    simp [FOwn]
  calc
    (∑ i, BiranII.jetLength (fun a : FOwn i => n ⟨i,a.val⟩)) =
        ∑ i, ∑ a ∈ FOwn i, BiranII.tri (n ⟨i,a⟩) := by
      apply Finset.sum_congr rfl
      intro i _hi
      unfold BiranII.jetLength
      exact Finset.sum_coe_sort (FOwn i) (fun a : η i => BiranII.tri (n ⟨i,a⟩))
    _ = ∑ a ∈ s, BiranII.tri (n a) :=
      (Finset.sum_sigma (Finset.univ : Finset ι) FOwn (fun a => BiranII.tri (n a))).symm.trans
        (congrArg (fun ss : Finset (Σ i, η i) => ∑ a ∈ ss, BiranII.tri (n a)) hS)

private theorem exactEulerCancellation
    (h0 h1 b0 b1 rΘ rBase old inner T V S G H : ℕ)
    (h0sum : h0+rΘ=old+inner) (hOld : old+rBase=b0)
    (hInner : inner+T=(V+S)+G)
    (h1sum : h1+rΘ+rBase=S+b1+V+G) (hPart : T=H) :
    (h0 : ℤ)-(h1 : ℤ)=(b0 : ℤ)-(b1 : ℤ)-(H : ℤ) := by omega

private theorem sameNativeChosenEuler
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (rX : X ⟶ Spec (CommRingCat.of k)) (π : Y ⟶ Spec (CommRingCat.of k))
    {ι : Type w} [Finite ι] (I : X.IdealSheafData) (J : ι → X.IdealSheafData)
    (Mcentral : X.Modules) (p : ι → (Spec (CommRingCat.of k) ⟶ Y)) (D₀ : Y.Modules)
    (nV : ι → ℕ) {Marks : ι → Type w'} [Finite (Σ i, Marks i)]
    [DecidableEq (Σ i, Marks i)] (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) (P₀ : ∀ i, Marks i → k × k)
    (hEq : SelectedClosedLineEqualizer I J Mcentral) :
    let _ : ∀ i, Finite (Marks i) := fun i =>
      Finite.of_injective (fun mm => (⟨i,mm⟩ : Σ j, Marks j)) (by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    let _ : ∀ i, Fintype (Marks i) := fun i => Fintype.ofFinite (Marks i)
    let FOwn : ∀ i, Finset (Marks i) := fun i => Finset.univ.filter
      (fun mm => (⟨i,mm⟩ : Σ j, Marks j) ∈ sH)
    let hWeight (i : ι) : Marks i → ℕ := fun mm => nH ⟨i,mm⟩
    ChosenPhysicalNativeHOneTotalDefect k rX π I J Mcentral p D₀ nV FOwn hWeight P₀ →
    SelectedOldHZeroRankAllLabels k (I.subschemeι ≫ rX) π
      ((Scheme.Modules.pullback I.subschemeι).obj Mcentral) p D₀ nV →
    (∀ i, SelectedVerticalPZeroHZeroRank k ((J i).subschemeι ≫ rX)
      ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral)
      (FOwn i) (P₀ i) (hWeight i) (nV i)) →
    ChosenPhysicalTruncatedEuler k rX π Mcentral D₀ sH nH := by
  intro finiteMarks fintypeMarks FOwn hWeight hOne hOld hVert
  let _ : ∀ i, Finite (Marks i) := finiteMarks
  let _ : ∀ i, Fintype (Marks i) := fintypeMarks
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rX⟩
  let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let Kbase : Y.IdealSheafData := ∏ i ∈ (Finset.univ : Finset ι), (p i).ker ^ nV i
  let f := nativeActualGroundSectionsMap k (nativePushPullLineUnit Kbase.subschemeι D₀)
  let Θ := nativeSelectedClosedLineDifference k I J Mcentral
  let rΘ := Module.finrank k (LinearMap.range Θ)
  let rBase := Module.finrank k (LinearMap.range f)
  let h0 := Module.finrank k (Cohomology Mcentral 0)
  let h1 := Module.finrank k (Cohomology Mcentral 1)
  let b0 := Module.finrank k (Cohomology D₀ 0)
  let b1 := Module.finrank k (Cohomology D₀ 1)
  let old := Module.finrank k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj Mcentral) 0)
  let inner (i : ι) := Module.finrank k
    (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral) 0)
  let T (i : ι) := BiranII.jetLength (fun a : FOwn i => hWeight i a.val)
  let Gamma (i : ι) : ℕ := Module.finrank k
    (BiranII.Targets k (fun a : FOwn i => hWeight i a.val) ⧸
      LinearMap.range (BiranII.atSites (fun a : FOwn i => hWeight i a.val)
        (fun a : FOwn i => P₀ i a.val) (nV i+1)))
  let eClosed (Q : X.IdealSheafData) :
      nativeClosedGlobalLine Q Mcentral ≃ₗ[k]
        Cohomology ((Scheme.Modules.pullback Q.subschemeι).obj Mcentral) 0 :=
    (cohomologyZeroBaseLinearEquiv k X (nativePushPullLine Q.subschemeι Mcentral)).symm.trans
      (nativeClosedIdealActualCohomologyEquiv k Q Mcentral 0)
  let _ : Module.Finite k (Cohomology ((Scheme.Modules.pullback I.subschemeι).obj Mcentral) 0) :=
    hOld.1
  let _ : ∀ i, Module.Finite k
      (Cohomology ((Scheme.Modules.pullback (J i).subschemeι).obj Mcentral) 0) :=
    fun i => (hVert i).1
  let _ : Module.Finite k (nativeClosedGlobalLine I Mcentral) :=
    Module.Finite.equiv (eClosed I).symm
  let _ : ∀ i, Module.Finite k (nativeClosedGlobalLine (J i) Mcentral) :=
    fun i => Module.Finite.equiv (eClosed (J i)).symm
  obtain ⟨eΘ,_⟩ := actual_native_selected_closed_line_linear_equalizer k I J Mcentral hEq
  let e : Cohomology Mcentral 0 ≃ₗ[k] LinearMap.ker Θ :=
    (cohomologyZeroBaseLinearEquiv k X Mcentral).trans eΘ
  have hFin : Module.Finite k (Cohomology Mcentral 0) := Module.Finite.equiv e.symm
  have h0sum : h0 + rΘ = old + ∑ i, inner i := by
    have hR := Θ.finrank_range_add_finrank_ker
    change rΘ + Module.finrank k (LinearMap.ker Θ) =
      Module.finrank k (nativeClosedGlobalLine I Mcentral ×
        (∀ i, nativeClosedGlobalLine (J i) Mcentral)) at hR
    rw [Module.finrank_prod,Module.finrank_pi_fintype] at hR
    have hO : Module.finrank k (nativeClosedGlobalLine I Mcentral) = old :=
      (eClosed I).finrank_eq
    have hI : (∑ i, Module.finrank k (nativeClosedGlobalLine (J i) Mcentral)) =
        ∑ i, inner i :=
      Finset.sum_congr rfl (fun i _ => (eClosed (J i)).finrank_eq)
    have hK : h0 = Module.finrank k (LinearMap.ker Θ) := e.finrank_eq
    rw [hO,hI,← hK] at hR
    exact (Nat.add_comm _ _).trans hR
  have hOldRank : old + rBase = b0 := hOld.2
  have hInnerSum : (∑ i, (inner i + T i)) =
      ∑ i, (BiranII.tri (nV i+1) + Gamma i) :=
    Finset.sum_congr rfl (fun i _ => (hVert i).2)
  simp only [Finset.sum_add_distrib] at hInnerSum
  have hTriSum : (∑ i, BiranII.tri (nV i+1)) =
      BiranII.jetLength nV + ∑ i, (nV i+1) := by
    calc
      _ = ∑ i, (BiranII.tri (nV i) + (nV i+1)) :=
        Finset.sum_congr rfl (fun i _ => (BiranII.tri_step (nV i)).trans (Nat.add_assoc _ _ _))
      _ = _ := Finset.sum_add_distrib
  have hInnerRank : (∑ i, inner i) + (∑ i, T i) =
      (BiranII.jetLength nV + ∑ i, (nV i+1)) + ∑ i, Gamma i :=
    hInnerSum.trans (congrArg (fun z : ℕ => z + ∑ i, Gamma i) hTriSum)
  have hPart : (∑ i, T i) = ∑ a ∈ sH, BiranII.tri (nH a) :=
    selectedSigmaJetLengthPartition sH nH
  have h1sum : h1 + rΘ + rBase =
      (∑ i, (nV i+1)) + b1 + BiranII.jetLength nV + ∑ i, Gamma i := hOne.2
  change Module.Finite k (Cohomology Mcentral 0) ∧
    Module.Finite k (Cohomology Mcentral 1) ∧
    (h0 : ℤ) - (h1 : ℤ) = (b0 : ℤ) - (b1 : ℤ) -
      (↑(∑ a ∈ sH, BiranII.tri (nH a)) : ℤ)
  exact ⟨hFin,hOne.1,exactEulerCancellation h0 h1 b0 b1 rΘ rBase old
    (∑ i, inner i) (∑ i, T i) (BiranII.jetLength nV) (∑ i, (nV i+1))
    (∑ i, Gamma i) (∑ a ∈ sH, BiranII.tri (nH a))
    h0sum hOldRank hInnerRank h1sum hPart⟩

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
private def oldHZeroRankOnSameCentral (xs : Array Expr) (hWeak hBase hAll : Expr) : MetaM Expr := do
  let a ← outerApp
    ``BiranII.OriginalSecondSelectedStrictOldHZeroRankAllLabels.actual_original_second_selected_strict_old_HZero_rank_all_labels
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

private def upperHZeroRankOnSameCentral (xs : Array Expr) (vE hvE hAll hFrame hGraph hReg hCut : Expr) : MetaM Expr := do
  withLocalDeclD `i (← physicalLocalLookup xs `ι) fun i => do
    let axes ← restrictSigma xs i (← physicalLocalLookup xs `hAxes)
    let reg ← restrictSigma xs i hReg
    let (_,hMove) ← andParts (mkApp (← physicalLocalLookup xs `_hNums) i)
    let a ← outerApp
      ``BiranII.OriginalSecondSelectedCentralVerticalPrescribedPZeroHZeroRank.actual_original_selected_central_vertical_prescribed_PZero_HZero_rank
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

private def actualEulerProof (xs : Array Expr) (vE hvE hSelected hBase : Expr) : MetaM Expr := do
  let hAll ← allSelected xs
  let chart ← outerApp ``BiranII.OriginalPhysicalFamilyOwnChartFields.actual_original_physical_family_own_chart_fields xs
  let chart := mkAppN chart #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hEach]
  let (hGraph,hRegCut) ← andParts chart
  let (hReg,hCut) ← andParts hRegCut
  let hWeak ← weakGraph hGraph
  let framed ← outerApp
    ``BiranII.OriginalSecondSelectedCentralFixedResidueFramed.actual_original_second_selected_central_weighted_framed_equalizer_on_residue
    xs #[ (`hPoint,← physicalLocalLookup xs `hPointE)]
  let framed := mkAppN framed #[← physicalLocalLookup xs `V',← physicalLocalLookup xs `hOwn,
    ← physicalLocalLookup xs `hForeign,hWeak,hReg,hCut,← physicalLocalLookup xs `α,
    ← physicalLocalLookup xs `hα,← physicalLocalLookup xs `hPoint]
  let (_,hFrameEq) ← andParts framed
  let (hFrame,hEq) ← andParts hFrameEq
  let hOld ← oldHZeroRankOnSameCentral xs hWeak (← physicalLocalLookup xs `_hFinite) hAll
  let hVert ← upperHZeroRankOnSameCentral xs vE hvE hAll hFrame hGraph hReg hCut
  let oneName := ``BiranII.PhysicalChosenResidueTotalHOneDefect.actual_original_physical_chosen_residue_HOne_total_defect
  let ci ← getConstInfo oneName
  let mut args : Array Expr := #[]
  for x in xs ++ #[vE,hvE,hSelected,hBase] do
    unless (← x.fvarId!.getDecl).isLet true do args := args.push x
  let hOne := mkAppN (mkConst oneName (ci.levelParams.map Level.param)) args
  let over ← baseOverrides xs
  let comb ← outerApp ``sameNativeChosenEuler xs (over ++ #[ (`hEq,hEq)])
  return mkAppN comb #[hOne,hOld,hVert]

set_option maxRecDepth 4096 in
run_cmd do
  let schema := ``BiranII.PhysicalCornerLocalContinuationChosenLiftSchema.actual_physical_corner_local_continuation_chosen_lift_statement
  let .defnInfo d ← getConstInfo schema | throwError "Expected exact checked chosen original continuation statement"
  let statement ← IO.mkRef (none : Option Expr)
  let proof ← liftTermElabM <| withExactChosenPhysicalContinuation fun xs _ vE hvE hSelected _raw => do
    let hb ← outerApp ``ChosenBaseHOneFinite xs
    withLocalDeclD `hBase hb fun hBase => do
      let t ← outerApp ``ChosenPhysicalTruncatedEuler xs (← baseOverrides xs)
      let all := xs ++ #[vE,hvE,hSelected,hBase]
      let ty ← mkForallFVars all t (generalizeNondepLet := false)
      statement.set (some ty)
      let p ← actualEulerProof xs vE hvE hSelected hBase
      let p ← instantiateMVars p
      if p.hasMVar then throwError "Unexpected metavariable in exact chosen truncated Euler proof"
      mkLambdaFVars all p (generalizeNondepLet := false)
  let some ty ← statement.get | throwError "Missing exact chosen truncated Euler statement"
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !proof.hasFVar && !proof.hasLooseBVars && !proof.hasMVar do
    throwError "Exact chosen truncated Euler statement/proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalChosenResidueTruncatedEuler.actual_original_physical_chosen_residue_truncated_euler
    levelParams := d.levelParams, type := ty, value := proof })

end BiranII.PhysicalChosenResidueTruncatedEuler
