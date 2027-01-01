import BiranIIActualOriginalPropositionFourFive

namespace BiranII.JointOrdinary.Literal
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
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem literal_original_small_plane_printed_claim
    {k : Type u} [Field k] {s : ℕ} (p : Fin s → k × k)
    (h : OriginalSmallPlaneProposition p) :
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
      let Ω (w : Fin s → ℝ) : Prop := (∀ i,0<w i) ∧ (∑ i, w i^2)=1
      let exactSequence (w : Fin s → ℝ) : Prop :=
        ∃ (a : ℕ → Fin s → ℕ) (c : ℕ → ℕ),
          let R (j : ℕ) := Real.sqrt (∑ i,(a j i : ℝ)^2)
          Tendsto R atTop atTop ∧
          (∀ i, Tendsto (fun j => (a j i : ℝ)/R j) atTop (𝓝 (w i))) ∧
          ∀ j, 0 < BiranII.jetLength (a j) ∧
            (BiranII.tri (c j) ≤ BiranII.jetLength (a j) ∧
              BiranII.jetLength (a j) < BiranII.tri (c j+1)) ∧
            (let l := if BiranII.tri (c j) = BiranII.jetLength (a j) then c j-1 else c j
             let u := if BiranII.tri (c j) = BiranII.jetLength (a j) then c j else c j+1
             planeDim (a j) p l = BiranII.tri l-BiranII.jetLength (a j) ∧
             planeDim (a j) p u = BiranII.tri u-BiranII.jetLength (a j))
      (∀ w, Ω w → (exactSequence w ↔ nef w)) ∧
      (∀ w, Ω w → exactSequence w →
        (∀ i, ∃ q : ℚ, w i = (q : ℝ)) ∧
        (∀ (m : Fin s → ℕ) (r : ℝ), 0 < r →
          (∀ i, (m i : ℝ) = r*w i) → ∀ d : ℕ,
            planeDim m p d = BiranII.tri d-BiranII.jetLength m)) ∧
      (∀ U : Set (Fin s → ℝ), IsOpen U →
        (∀ w ∈ U, Ω w → exactSequence w) →
        ∀ w ∈ U, ¬ Ω w) :=
  actual_original_small_plane_printed_claim p h


/-- Literal audit of the actual countable family, its dense locus, every
extension field, and a physical common marking over an uncountable field.
The preceding raw literal independently expands the native proposition. -/
theorem literal_original_proposition_four_five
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
        OriginalPrintedSmallPlaneProposition p) :=
  actual_original_proposition_four_five k s hs₂ hs₉


end
end BiranII.JointOrdinary.Literal
