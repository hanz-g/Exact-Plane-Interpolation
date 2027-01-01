import EPIPaperILocalRestriction

/-! The pole space may have dimension up to a minus the dimension of the prescribed subspace -/
namespace EPI.MovingZero.Binary
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap BiranII
open scoped Polynomial
variable {K : Type*} [Field K] {a e k : ℕ}
variable {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
variable {S Z : Submodule K (Binary K)} {B : Submodule K K[X]}
    {r : PowerSeries K} {i : U →ₗ[K] PowerSeries K}


theorem Polar.separates_small [FiniteDimensional K S] (h : Polar r S B)
    (v : finrank K B + finrank K U ≤ a)
    (g : ordinaryAt B (PowerSeries.constantCoeff r))
    (z : Function.Injective (((frame r a S).jets (finrank K U)).comp i)) :
    ∀ᶠ t in cofinite, ∀ (x : S) (u : U), read r a t x.val = i u → x = 0 ∧ u = 0 := by
  have inj : Function.Injective i := fun _ _ e =>
    z (congrArg ((frame r a S).jets (finrank K U)) e)
  have f : min (finrank K (range i)) (finrank K U) ≤
      finrank K ((range i).map ((frame r a S).jets (finrank K U))) := by
    rw [← LinearMap.range_comp,finrank_range_of_inj z]
    exact min_le_right _ _
  filter_upwards [h.generic v g (range i) f] with t m
  obtain ⟨b,j⟩ := m
  rw [finrank_range_of_inj inj,min_self,← LinearMap.range_comp] at j
  let L := (S.map (read r a t)).mkQ.comp i
  have w : Function.Injective L := by
    have y := L.finrank_range_add_finrank_ker
    rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
    change finrank K U ≤ finrank K (LinearMap.range L) at j
    omega
  intro x u c
  have n : u = 0 := by
    apply w
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.val,x.property,c⟩
  subst u
  exact ⟨b (c.trans ((map_zero i).trans (map_zero _).symm)),rfl⟩

end
end EPI.MovingZero.Binary
