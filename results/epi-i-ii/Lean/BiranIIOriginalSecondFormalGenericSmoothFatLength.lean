import BiranIIOriginalSecondFormalGenericPlaneFatLength
import BiranIIOriginalSurfaceMarkedCoordinateRoster
import BiranIIOriginalMarkedWeightedJetSectionsFinite

/-! Actual marked thick sections on the original same generic T of any
smooth proper surface Y of relative dimension two. The actual same T≅Y_L
gives smoothness; the already checked A pruned coordinate roster is
applied to the SAME selected marks, not reselected geometric points.
Reuse the original full-label triangular length with the literal
Finset subtype s and its exact ideal product. -/
namespace BiranII.OriginalSecondFormalGenericSmoothFatLength
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstSelectedFormalGenericIso
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalSecondBaseChangedWeightedMarkRoster
open BiranII.OriginalSurfaceMarkedCoordinateRoster BiranII.OriginalMarkedWeightedJetSectionsFinite
open BiranII.NativeClosedLineDiagram BiranII.OriginalSecondFormalGenericPlaneFatLength
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'

private theorem actual_smooth_selected_fat_length
    (Kη : Type u) [Field Kη] {T : Scheme.{u}}
    (rT : T ⟶ Spec (CommRingCat.of Kη))
    [SmoothOfRelativeDimension 2 rT] [IsSeparated rT]
    {ν : Type w'} (s : Finset ν) (mSel : ν → (Spec (CommRingCat.of Kη) ⟶ T))
    (hClosed : ∀ a, IsClosedImmersion (mSel a))
    (hm : ∀ a, mSel a ≫ rT = 𝟙 _)
    (hd : Pairwise (fun a b => Disjoint (((mSel a).ker).support : Set ↥T)
      (((mSel b).ker).support : Set ↥T)))
    (weight : ν → ℕ) (K : T.IdealSheafData)
    (hK : K = ∏ a ∈ s, (mSel a).ker ^ weight a)
    (Q : T.Modules) (hQ : HasNativeCofinalFrames Q) :
    let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
    Module.Finite Kη Γ(nativePushPullLine K.subschemeι Q,⊤) ∧
      Module.finrank Kη Γ(nativePushPullLine K.subschemeι Q,⊤) =
        ∑ a ∈ s, BiranII.tri (weight a) := by
  classical
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  let m (a : s) := mSel a.val
  have hSup (a : ν) : ((mSel a).ker.support : Set ↥T) = Set.range (mSel a) := by
    let _ : IsClosedImmersion (mSel a) := hClosed a
    rw [Scheme.Hom.support_ker,(mSel a).isClosedEmbedding.isClosed_range.closure_eq]
  have hDistinct : Function.Injective (fun a : s => m a (⊥ : PrimeSpectrum Kη)) := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hA : mSel a.val (⊥ : PrimeSpectrum Kη) ∈ ((mSel a.val).ker.support : Set ↥T) := by
      rw [hSup]
      exact ⟨_,rfl⟩
    have hB : mSel a.val (⊥ : PrimeSpectrum Kη) ∈ ((mSel b.val).ker.support : Set ↥T) := by
      rw [hSup]
      exact ⟨_,hab.symm⟩
    exact Set.disjoint_left.mp (hd hne) hA hB
  have hGround (a : s) : m a ≫ rT = 𝟙 _ := hm a.val
  obtain ⟨A,alg,v,hv,hOpen,hOwn,coord,hAvoid,hEt,_hKer⟩ :=
    actual_original_surface_marked_pruned_coordinate_roster rT m hGround hDistinct
  let _ : ∀ a : s, Algebra Kη (A a) := alg
  let _ : ∀ a : s, IsOpenImmersion (v a) := hOpen
  have hF : Module.Finite Kη Γ(nativePushPullLine
      (∏ a : s, (m a).ker ^ weight a.val).subschemeι Q,⊤) ∧
      Module.finrank Kη Γ(nativePushPullLine
        (∏ a : s, (m a).ker ^ weight a.val).subschemeι Q,⊤) =
        BiranII.jetLength (fun a : s => weight a.val) :=
    actual_original_marked_weighted_jet_sections_exact_length rT m hGround
      (fun a => (A a : Type u)) v hv hAvoid hOwn coord hEt (fun a : s => weight a.val) Q hQ
  have hKsub : (∏ a : s, (m a).ker ^ weight a.val) = K :=
    (Finset.prod_attach s (fun a => (mSel a).ker ^ weight a)).trans hK.symm
  rw [hKsub] at hF
  exact ⟨hF.1,hF.2.trans (Finset.sum_attach s (fun a => BiranII.tri (weight a)))⟩

variable {k : Type u} [Field k] {Y : Scheme.{u}}
local notation "L" => (FractionRing (PowerSeries k))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)

theorem actual_original_second_formal_generic_smooth_marked_fat_sections_exact_length
    (π : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π]
    {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    {R : Type u} [CommRing R] [Algebra k R]
    {Marks : ι → Type w'} [Finite (Σ i, Marks i)]
    (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → (OriginalFirstPhysicalRosterEntry (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (owns := owns)) i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (Spec (CommRingCat.of R)).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ)
    (hProper : IsProper π) (D₀ : Y.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let _X₀ := pullback (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let pX := pullback.snd (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := iL ≫ l
    let T := pullback pE g
    let f := pullback.fst pE g
    let rT := pullback.snd pE g
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') :=
      originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v) (hv := hv)
        (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M E
    let K := (∏ a ∈ s, (qE a).ker ^ weight a).comap f
    let pZ := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let toY : T ⟶ Y := pZ ≫ ((originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫ pullback.fst π (originalParameterProjection k))
    let Qη := (Scheme.Modules.pullback toY).obj D₀
    ∀ (V : (Σ i, Marks i) → X'.affineOpens)
      (_hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
      (_hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      FormalGenericSelectedFatTarget L g f rT qE s weight K Qη := by
  classical
  intro X₀ pX X' pE g T f rT qE K pZ toY Qη V hOwn hOther
  let _ : IsProper π := hProper
  let _ : IsSeparated π := inferInstance
  obtain ⟨e,hL,_hY,_hPar⟩ := actual_original_first_selected_formal_generic_iso
    (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  have hGround : e.hom ≫ pullback.snd π gk = rT := hL
  let _ : SmoothOfRelativeDimension 0 e.hom := inferInstance
  let _ : SmoothOfRelativeDimension 2 (pullback.snd π gk) := inferInstance
  let _ : SmoothOfRelativeDimension 2 rT := by
    rw [← hGround]
    exact AlgebraicGeometry.smoothOfRelativeDimension_comp
      (n := 0) (m := 2) (f := e.hom) (pullback.snd π gk)
  let _ : IsProper rT := by
    rw [← hGround]
    infer_instance
  let _ : IsSeparated rT := inferInstance
  have hQη : HasNativeCofinalFrames Qη := pullback_hasNativeCofinalFrames toY D₀ hD₀
  obtain ⟨mSel,hm,hDisj,hK⟩ := actual_original_second_base_changed_weighted_mark_roster
    (π := π) (A := A) (v := v) (hv := hv) (I := I)
    (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E g s weight V hOwn hOther
  obtain ⟨hFinite,hLen⟩ := actual_smooth_selected_fat_length L rT s mSel
    (fun a => (hm a).2.2.1) (fun a => (hm a).2.1) hDisj weight K hK Qη hQη
  exact ⟨mSel,hm,hDisj,hK,hFinite,hLen⟩

end
end BiranII.OriginalSecondFormalGenericSmoothFatLength
