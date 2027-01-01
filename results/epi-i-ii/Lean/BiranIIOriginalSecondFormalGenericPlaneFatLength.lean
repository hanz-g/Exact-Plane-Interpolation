import BiranIINativeModelPlaneSelectedFatLength
import BiranIIOriginalSecondBaseChangedWeightedMarkRoster
import BiranIIOriginalFirstSelectedFormalGenericPlaneHOneVanishing
import EPIActualNativeFrameTransport
import EPIPaperICriticalOriginalProjectivePlaneProper

/-! Exact finite fat target and length of the SAME original formal
generic T and marked roster. Use the actual base-changed qE along
the given l, the actual polynomial-plane model eT from the original
first generic iso, and genuine cofinal pulled line Qη. No new H0 kernel. -/
namespace BiranII.OriginalSecondFormalGenericPlaneFatLength
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalPointedCoordinateGraph BiranII.OriginalFirstSelectedFormalGenericIso
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalSecondBaseChangedWeightedMarkRoster
open BiranII.NativeModelPlaneSelectedFatLength BiranII.NativeClosedLineDiagram
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.ActualPolynomialProjectiveBaseChange
open EPIPaperI.CriticalOriginalProjectivePlaneProper
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w w'

def FormalGenericSelectedFatTarget
    (Kη : Type u) [Field Kη] {E X T : Scheme.{u}} {ν : Type w'}
    (g : Spec (CommRingCat.of Kη) ⟶ E) (f : T ⟶ X)
    (rT : T ⟶ Spec (CommRingCat.of Kη)) (qE : ν → (E ⟶ X))
    (s : Finset ν) (weight : ν → ℕ) (K : T.IdealSheafData)
    (Qη : T.Modules) : Prop :=
  let _ : T.Over (Spec (CommRingCat.of Kη)) := ⟨rT⟩
  ∃ mSel : ν → (Spec (CommRingCat.of Kη) ⟶ T),
    (∀ a, IsPullback (mSel a) g f (qE a) ∧
      mSel a ≫ rT = 𝟙 (Spec (CommRingCat.of Kη)) ∧
      IsClosedImmersion (mSel a) ∧ (mSel a).ker = (qE a).ker.comap f) ∧
    Pairwise (fun a b => Disjoint (((mSel a).ker).support : Set ↥T)
      (((mSel b).ker).support : Set ↥T)) ∧
    K = (∏ a ∈ s, (mSel a).ker ^ weight a) ∧
    Module.Finite Kη Γ(nativePushPullLine K.subschemeι Qη,⊤) ∧
    Module.finrank Kη Γ(nativePushPullLine K.subschemeι Qη,⊤) =
      ∑ a ∈ s, BiranII.tri (weight a)

variable {k : Type u} [Field k]
local notation "PG" => (MvPolynomial.homogeneousSubmodule (Fin 3) k)
local notation "Yplane" => (Proj PG)
local notation "πplane" => (Proj.toSpecCoeff (R := k) PG)
local notation "L" => (FractionRing (PowerSeries k))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "iL" => (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) L)))
local notation "qe" => (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PowerSeries k) PowerSeries.X)

theorem actual_original_second_formal_generic_fin3_marked_fat_sections_exact_length
    {ι : Type w} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ Yplane))
    (hbase : ∀ i, p i ≫ πplane = 𝟙 (Spec (CommRingCat.of k)))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Yplane) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ πplane = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (I : (pullback πplane (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := πplane) (p := p) (hbase := hbase) i).ker)
    (avoid : ∀ i j, j ≠ i → Disjoint (Set.range (v i)) (Set.range (p j)))
    (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))
    {R : Type u} [CommRing R] [Algebra k R]
    {Marks : ι → Type w'} [Finite (Σ i, Marks i)]
    (t : R) (r : R →+* k)
    (M : ∀ i, Marks i → (OriginalFirstPhysicalRosterEntry (π := πplane) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase) (owns := owns)) i t r)
    (h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (Spec (CommRingCat.of R)).Opens) [IsAffine E.toScheme]
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E.toScheme)
    (hl : (l ≫ E.ι) ≫ mu t = Spec.map (CommRingCat.ofHom qe))
    (s : Finset (Σ i, Marks i)) (weight : (Σ i, Marks i) → ℕ) (n : ℕ) :
    let _X₀ := pullback (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let pX := pullback.snd (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let X' := pullback pX E.ι
    let pE := pullback.snd pX E.ι
    let g := iL ≫ l
    let T := pullback pE g
    let f := pullback.fst pE g
    let rT := pullback.snd pE g
    let qE : (Σ i, Marks i) → (E.toScheme ⟶ X') :=
      originalFirstPhysicalSigmaOpenMark (π := πplane) (A := A) (v := v) (hv := hv)
        (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) t r M E
    let K := (∏ a ∈ s, (qE a).ker ^ weight a).comap f
    let pZ := (f ≫ pullback.fst pX E.ι) ≫ pullback.fst (originalGluedFirstToParameter (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) (mu t)
    let toY : T ⟶ Yplane := pZ ≫ ((originalFirstGluedToProduct (π := πplane) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)) ≫ pullback.fst πplane (originalParameterProjection k))
    let D₀ : (Proj PG).Modules := Proj.twistingSheaf PG (n : ℤ)
    let Qη := (Scheme.Modules.pullback toY).obj D₀
    ∀ (V : (Σ i, Marks i) → X'.affineOpens)
      (_hOwn : ∀ a, (⊤ : E.toScheme.Opens) ≤ (qE a) ⁻¹ᵁ (V a).val)
      (_hOther : ∀ a b, b ≠ a → Disjoint ((V a).val : Set ↥X') (Set.range (qE b))),
      FormalGenericSelectedFatTarget L g f rT qE s weight K Qη := by
  classical
  intro X₀ pX X' pE g T f rT qE K pZ toY D₀ Qη V hOwn hOther
  let _ : IsProper πplane := original_projective_plane_to_coefficient_isProper k
  let _ : IsSeparated πplane := inferInstance
  obtain ⟨e,hL,_hY,_hPar⟩ := actual_original_first_selected_formal_generic_iso
    (π := πplane) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
    (I := I) (hI := hI) (avoid := avoid) (owns := owns) t E l hl
  let gfrac := MvPolynomial.homogeneousSubmodule (Fin 3) L
  let Pfrac := Proj gfrac
  let piFrac := Proj.toSpecCoeff (R := L) gfrac
  have Hs := actual_native_polynomial_projective_scalar_cartesian (Fin 3) k L
  let eT : T ≅ Pfrac := e ≪≫ Hs.isoPullback.symm
  have hTground : eT.hom ≫ piFrac = rT := by
    calc
      _ = e.hom ≫ (Hs.isoPullback.inv ≫ piFrac) := Category.assoc _ _ _
      _ = e.hom ≫ pullback.snd πplane gk := congrArg (e.hom ≫ ·) Hs.isoPullback_inv_snd
      _ = _ := hL
  have hCov : (⨆ i : Fin 3, Proj.basicOpen PG (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PG MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hD₀ : HasNativeCofinalFrames D₀ :=
    proj_hasNativeCofinalFrames (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) k)
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) hCov (n : ℤ)
  have hQη : HasNativeCofinalFrames Qη := pullback_hasNativeCofinalFrames toY D₀ hD₀
  obtain ⟨mSel,hm,hDisj,hK⟩ := actual_original_second_base_changed_weighted_mark_roster
    (π := πplane) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) t r M h0 E g s weight V hOwn hOther
  obtain ⟨hFinite,hLen⟩ := actual_native_model_plane_selected_fat_length L rT eT hTground s
    mSel (fun a => (hm a).2.2.1) (fun a => (hm a).2.1) hDisj weight K hK Qη hQη
  exact ⟨mSel,hm,hDisj,hK,hFinite,hLen⟩

end
end BiranII.OriginalSecondFormalGenericPlaneFatLength
