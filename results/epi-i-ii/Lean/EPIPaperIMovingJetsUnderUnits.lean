import EPIPaperIMovingKernelReadout

/-! An arbitrary unit change of the residual frame preserves the small ordinary jet test -/
namespace EPI.MovingZero.Binary
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}
variable {U : Type*} [AddCommGroup U] [Module K U]
variable {S Z : Submodule K (Binary K)} {B : Submodule K K[X]}
    {r : PowerSeries K} {i : U →ₗ[K] PowerSeries K}


theorem initialJets_zero (u : U) :
    initialJets i e u = 0 ↔ PowerSeries.X ^ e ∣ i u := by
  rw [PowerSeries.X_pow_dvd_iff]
  exact ⟨fun h n l => congrFun h ⟨n,l⟩,fun h => funext fun j => h j j.isLt⟩

theorem unit_preserves_jets (b : PowerSeries K) (h : IsUnit b)
    (k : Function.Injective (initialJets i e)) :
    Function.Injective (initialJets ((LinearMap.mulLeft K b).comp i) e) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u z
  have w : PowerSeries.X ^ e ∣ b * i u := (initialJets_zero _).mp z
  have t : PowerSeries.X ^ e ∣ i u := by
    obtain ⟨g,rfl⟩ := h
    have q := dvd_mul_of_dvd_right w ((g⁻¹ : (PowerSeries K)ˣ) : PowerSeries K)
    simpa only [← mul_assoc,Units.inv_mul,one_mul] using q
  exact k (((initialJets_zero u).mpr t).trans (map_zero _).symm)

end
end EPI.MovingZero.Binary
