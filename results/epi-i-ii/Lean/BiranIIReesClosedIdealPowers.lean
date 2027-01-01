import BiranIIReesClosedIdealGamma
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Combine the all-powers comparison with the actual global closed-ideal kernel. The separate
identification as the invertible ideal sheaf O(-nE) is not assumed here. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K A] (p : A →ₐ[K] K)

def actualStandardSmoothClosedIdealPowerEquiv (n : ℕ) :
    ↥(atPoint p ^ n) ≃ₗ[A] ↥((actualReesClosedGammaIdeal (atPoint p) n).restrictScalars A) := by
  let I := atPoint p
  let R := reesProjGamma I
  let H : Ideal R := projReadIdeal (actualReesProjRead I) n
  let J : Ideal R := actualReesClosedGammaIdeal I n
  have e : H = J := (actualReesClosedGammaIdeal_eq I n).symm
  exact (actualReesProjGamma_powerEquiv p n).trans
    (LinearEquiv.ofEq (H.restrictScalars A) (J.restrictScalars A)
      (congrArg (fun T : Ideal R => T.restrictScalars A) e))

end
end BiranII
