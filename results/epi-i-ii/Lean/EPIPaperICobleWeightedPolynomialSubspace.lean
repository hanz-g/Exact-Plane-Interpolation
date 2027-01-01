import EPIPaperICobleWBranchSeries
import EPIProductTwistCoefficientBox

/-! The finite linear subspace of actual bivariate polynomial
coefficients satisfying the genuine branch-series weight at each
label. This is a space of constraints, not a statement that every
section of O(h,q) extends to the total family. -/
noncomputable section
namespace EPI.CobleWeightedPolynomialSubspace
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox
open scoped Polynomial
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K]

def weightedPolynomialSubspace {I : Type w} (a : I → K) (h q t : ℕ) :
    Submodule K (WChartRing K) where
  carrier := {p | p ∈ coefficientBox K h q ∧
    ∀ i, (branchParameter K)^t ∣ branchSeriesMap K (a i) p}
  zero_mem' := ⟨(coefficientBox K h q).zero_mem,fun i => by rw [map_zero]; exact dvd_zero _⟩
  add_mem' := by
    intro p r hp hr
    refine ⟨(coefficientBox K h q).add_mem hp.1 hr.1,?_⟩
    intro i
    rw [map_add]
    exact dvd_add (hp.2 i) (hr.2 i)
  smul_mem' := by
    intro c p hp
    refine ⟨(coefficientBox K h q).smul_mem c hp.1,?_⟩
    intro i
    rw [Algebra.smul_def,map_mul]
    exact dvd_mul_of_dvd_right (hp.2 i) _

theorem mem_weightedPolynomialSubspace_iff {I : Type w} (a : I → K) (h q t : ℕ)
    (p : WChartRing K) :
    p ∈ weightedPolynomialSubspace K a h q t ↔
      (∀ i j : ℕ, h < i ∨ q < j → (p.coeff j).coeff i = 0) ∧
        ∀ i, (branchParameter K)^t ∣ branchSeriesMap K (a i) p :=
  Iff.rfl

theorem weightedPolynomialSubspace_finite {I : Type w} (a : I → K) (h q t : ℕ) :
    FiniteDimensional K (weightedPolynomialSubspace K a h q t) := by
  have hle : weightedPolynomialSubspace K a h q t ≤ coefficientBox K h q :=
    fun _ hp => hp.1
  let f := (coefficientBoxLinearEquiv K h q).toLinearMap.comp (Submodule.inclusion hle)
  exact FiniteDimensional.of_injective f
    ((coefficientBoxLinearEquiv K h q).injective.comp (Submodule.inclusion_injective hle))

end EPI.CobleWeightedPolynomialSubspace
