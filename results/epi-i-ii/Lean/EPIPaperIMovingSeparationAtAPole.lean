import EPIPaperIMovingOneSmallImage
import EPIPaperILocalDivision

/-! Select a direction after fixing the pole and only then select a perturbation parameter -/
namespace EPI.MovingZero.Binary
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}
variable {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
variable {S Z : Submodule K (Binary K)} {B : Submodule K K[X]}
    {r : PowerSeries K} {i : U →ₗ[K] PowerSeries K}


def initialJets (i : U →ₗ[K] PowerSeries K) (d : ℕ) : U →ₗ[K] (Fin d → K) :=
  LinearMap.pi fun j => (PowerSeries.coeff j.val).comp i

theorem separate_at_pole [CharZero K] [FiniteDimensional K Z]
    (l : finrank K Z + finrank K U ≤ a)
    (h : divide Z (Polynomial.C PowerSeries.X) = ⊥)
    (j : Function.Injective (initialJets i (finrank K U))) :
    ∀ᶠ y in cofinite, ∀ r : PowerSeries K, PowerSeries.constantCoeff r = y →
      ∀ S : Submodule K (Binary K), FiniteDimensional K S →
      divide S (Polynomial.X - Polynomial.C r) ≤ Z →
      ∀ᶠ t in cofinite, ∀ (x : S) (u : U), read r a t x.val = i u → x = 0 ∧ u = 0 := by
  have d : finrank K (Z.map evaluate) + finrank K U ≤ a := by
    rwa [((regular_iff Z).mp h).no_loss]
  filter_upwards [ordinary_cofinite (Z.map evaluate)] with y b
  intro r z S fd g
  subst y
  exact (distinction r Z S h g).separates_small d b j

end
end EPI.MovingZero.Binary
