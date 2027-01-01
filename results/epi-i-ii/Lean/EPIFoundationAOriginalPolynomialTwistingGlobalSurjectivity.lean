import EPISharedHomogeneousNumerators
import EPIFoundationAOriginalPolynomialTwistingGlobalFractions

open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace EPIFoundationA.OriginalPolynomialTwisting
noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The three literal coordinate opens cover the original polynomial Proj. -/
theorem nativeCoordinateCharts_cover (K : Type u) [Field K] :
    (⨆ i : Fin 3, chart K i) = (⊤ : (plane K).Opens) :=
  Proj.iSup_basicOpen_eq_top (grading K) (coord K) (MvPolynomial.irrelevant_eq_span_X (Fin 3) K).le

/-- The chart numerators come from one homogeneous polynomial of degree d. -/
theorem globalCommonHomogeneousWitness {K : Type u} [Field K] (d : ℕ)
    (s : Γ(twist K d, (⊤ : (plane K).Opens))) :
    ∃ (p : (i : Fin 3) → ChartFraction K d i) (F : grading K d),
      (∀ i, globalRestriction i s = (p i).sectionOn (chart K i) le_rfl) ∧
      (∀ i, ((p i).numerator : Poly K) = coord K i ^ (p i).exponent * (F : Poly K)) ∧
      Proj.toTwistingSheaf (grading K) (rfl : (d : ℤ) = d) (⊤ : (plane K).Opens) F = s := by
  obtain ⟨p, hp, hc, hd⟩ := globalChartFractions d s
  obtain ⟨F, hnum⟩ := EPI.Shared.common_homogeneous_numerator (K := K) d
    (fun i => (p i).exponent) (fun i => (p i).numerator) 0 (hc 0) hd
  exact ⟨p, F, hp, hnum, EPI.Shared.Twist.glue (d := d) s
    (fun i => (p i).exponent) (fun i => (p i).numerator) hp F hnum⟩

/-- Every global section of O(d) for d ≥ 0 comes from a homogeneous polynomial. -/
theorem globalToTwistingSheaf_surjective (K : Type u) [Field K] (d : ℕ) :
    Function.Surjective
      (Proj.toTwistingSheaf (grading K) (rfl : (d : ℤ) = d) (⊤ : (plane K).Opens)) := by
  intro s
  obtain ⟨_, F, _, _, h⟩ := globalCommonHomogeneousWitness d s
  exact ⟨F, h⟩

end
end EPIFoundationA.OriginalPolynomialTwisting
