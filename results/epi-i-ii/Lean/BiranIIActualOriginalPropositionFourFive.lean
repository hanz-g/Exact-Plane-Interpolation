import BiranIIOriginalPrintedCriticalCutoffs
import EPICobleVeryGeneralSystemsFamily
import EPIActualPolynomialPlaneOrdinaryJoint

/-! The original printed very-general proposition is unconditional on
the countable generic marking: the existing exact universal polynomial
rank family supplies it on the same actual labelled surface. -/
namespace BiranII.JointOrdinary
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII EPIShared.ActualAtSitesMatrix
open EPI.CobleVeryGeneralSystems EPI.CobleVeryGeneralCountableAvoidance
open EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Paper II, Proposition 4.5 with the critical cutoffs and nonzero scales. -/
def OriginalPrintedSmallPlaneProposition
    {k : Type u} [Field k] {s : ℕ} (p : Fin s → k × k) : Prop :=
    let I := originalFiniteProjectiveCenter p
    let X := I.blowup
    let β := I.blowupToBase
    let _ : X.Over (Spec (.of k)) := ⟨β ≫ Proj.toSpecCoeff (grade k)⟩
    ∃ (hCart : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β).IsEffectiveCartier)
      (hInt : IsIntegral X) (hNoeth : AlgebraicGeometry.IsNoetherian X)
      (hProj : X.IsProjectiveOver k)
      (hFact : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
      (hdim : topologicalKrullDim X ≤ 2),
      let _ : IsIntegral X := hInt
      let _ : AlgebraicGeometry.IsNoetherian X := hNoeth
      let _ : X.IsProjectiveOver k := hProj
      let _ : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) := hFact
      let H := LineBundleClass.pullback β (originalPlaneHyperplaneClass k)
      let E (i : Fin s) : LineBundleClass X := (mk (hCart i).toInvertibleSheaf)⁻¹
      let N (w : Fin s → ℝ) : ℝ ⊗[ℤ] Additive (LineBundleClass X) :=
        (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul H + ∑ i, (-w i) ⊗ₜ[ℤ] Additive.ofMul (E i)
      let nef (w : Fin s → ℝ) : Prop :=
        ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm k hdim).baseChange ℝ (N w)
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))
      (∀ w, OriginalSmallPlaneUnit w → (OriginalPrintedSmallPlaneExactSequence p w ↔ nef w)) ∧
      (∀ w, OriginalSmallPlaneUnit w → OriginalPrintedSmallPlaneExactSequence p w →
        (∀ i, ∃ q : ℚ, w i = (q : ℝ)) ∧
        (∀ (m : Fin s → ℕ) (r : ℝ), 0 < r →
          (∀ i, (m i : ℝ) = r*w i) → ∀ d : ℕ, planeExact m p d)) ∧
      (∀ U : Set (Fin s → ℝ), IsOpen U →
        (∀ w ∈ U, OriginalSmallPlaneUnit w → OriginalPrintedSmallPlaneExactSequence p w) →
        ∀ w ∈ U, ¬ OriginalSmallPlaneUnit w)

theorem actual_original_small_plane_printed_claim
    {k : Type u} [Field k] {s : ℕ} (p : Fin s → k × k)
    (h : OriginalSmallPlaneProposition p) : OriginalPrintedSmallPlaneProposition p := by
  unfold OriginalSmallPlaneProposition at h
  unfold OriginalPrintedSmallPlaneProposition
  obtain ⟨hCart,hInt,hNoeth,hProj,hFact,hdim,hIff,hFull,hEmpty⟩ := h
  refine ⟨hCart,hInt,hNoeth,hProj,hFact,hdim,?_,?_,?_⟩
  · intro w hw
    exact (original_small_plane_printed_sequence_iff p w).trans (hIff w hw)
  · intro w hw hSeq
    obtain ⟨hRat,hScale⟩ := hFull w hw ((original_small_plane_printed_sequence_iff p w).mp hSeq)
    refine ⟨hRat,?_⟩
    intro m r hr hm d
    exact hScale m r hr.le hm d
  · intro U hU hAll w hw
    exact hEmpty U hU
      (fun v hv hV => (original_small_plane_printed_sequence_iff p v).mp (hAll v hv hV)) w hw

/-- Original very-general conclusion, proved by the already actual countable dense exceptional
family. In particular it is not conditional on a separate very-general rank hypothesis. Every
extension field and every tuple avoiding the same original polynomial tests works; over an
uncountable ground field an actual marked tuple exists. -/
theorem actual_original_proposition_four_five
    (k : Type u) [Field k] [CharZero k] (s : ℕ)
    (hs₂ : 2 ≤ s) (hs₉ : s ≤ 9) :
    ∃ f : SystemIndex (Fin s) → GenericMarkRing k (ι := Fin s),
      (∀ j,f j ≠ 0) ∧
      Dense {x : PrimeSpectrum (GenericMarkRing k (ι := Fin s)) |
        ∀ j,x ∈ PrimeSpectrum.basicOpen (f j)} ∧
      (∀ (L : Type u) [Field L] (e : k →+* L) (p : Fin s → L × L),
        (∀ j,MvPolynomial.eval₂Hom e (components p) (f j) ≠ 0) →
        Function.Injective (fun i=> (p i).1) ∧ Function.Injective p ∧
          OriginalPrintedSmallPlaneProposition p) ∧
      (∀ (_ : Uncountable k), ∃ p : Fin s → k × k,
        (∀ j,MvPolynomial.eval₂Hom (RingHom.id k) (components p) (f j) ≠ 0) ∧
        OriginalPrintedSmallPlaneProposition p) := by
  obtain ⟨f,hf,he⟩ := marked_systems_exceptional_family k (Fin s)
  have hAll (L : Type u) [Field L] (e : k →+* L) (p : Fin s → L × L)
      (hp : ∀ j,MvPolynomial.eval₂Hom e (components p) (f j) ≠ 0) :
      Function.Injective (fun i=> (p i).1) ∧ Function.Injective p ∧ OriginalPrintedSmallPlaneProposition p := by
    obtain ⟨hx,hp',hr⟩ := he L e p hp
    have hVG (m : Fin s → ℕ) (d : ℕ) : planeDim m p d = genericDim m d :=
      (hr m d).trans (planeDim_universal_eq_genericDim k m d)
    exact ⟨hx,hp',actual_original_small_plane_printed_claim p
      (actual_original_proposition_four_five_on_universal_roster hs₂ hs₉ p hp' hVG)⟩
  refine ⟨f,hf,dense_simultaneous_locus f hf,hAll,?_⟩
  intro hUnc
  let _ : Uncountable k := hUnc
  obtain ⟨p,hp,_⟩ := avoid_additional_tests f hf (fun _ : Unit => 1)
    (fun _ => one_ne_zero)
  exact ⟨p,hp,(hAll k (RingHom.id k) p hp).2.2⟩


end
end BiranII.JointOrdinary
