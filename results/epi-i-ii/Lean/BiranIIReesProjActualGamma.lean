import BiranIIReesProjActualRead
import BiranIIProjReadWithoutPair

set_option maxHeartbeats 45000
set_option synthInstance.maxHeartbeats 3000
namespace BiranII
noncomputable section
universe u
variable {A : Type u} [CommRing A] [IsDomain A]
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] [Algebra K A]
  [Algebra.FiniteType K A] [Algebra.IsStandardSmoothOfRelativeDimension 2 K A] (p : A →ₐ[K] K)

/-- All powers, including zero, for the actual Rees-Proj global ring. The target is the
ideal defined there by chart tests; this does not identify it with Γ of a sheaf twist. -/
def actualReesProjGamma_powerEquiv (n : ℕ) :
    ↥(atPoint p ^ n) ≃ₗ[A] ↥((projReadIdeal (actualReesProjRead (atPoint p)) n).restrictScalars A) := by
  have hr : ∃ t, Function.Injective (actualReesProjRead (atPoint p) t) := by
    obtain ⟨f, hf, g, hg, hn, _, _⟩ := standard_smooth_center_has_pair p
    exact ⟨⟨f, hf, hn⟩, actualReesProjRead_injective (atPoint p) ⟨f, hf, hn⟩⟩
  exact standard_smooth_projReadPowerEquiv p (actualReesProjRead (atPoint p)) hr n

end
end BiranII
