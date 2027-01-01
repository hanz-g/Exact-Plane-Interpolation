import EPIEllipticRectangleComparison

/-! The entire filtration is intrinsic on a formal disc over a field. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
open LinearMap Module
open scoped TensorProduct
variable {n d : ℕ} (e : PowerSeries K ≃ₐ[K] PowerSeries K)


theorem image_variable : X ∣ e X := by
  rw [X_dvd_iff]
  by_contra q
  have h : IsUnit (e X) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr q)
  have v := h.map e.symm
  rw [AlgEquiv.symm_apply_apply,isUnit_iff_constantCoeff,constantCoeff_X] at v
  exact not_isUnit_zero v

theorem order_map {x : PowerSeries K} (h : X^d ∣ x) : X^d ∣ e x := by
  have u := map_dvd e h
  rw [map_pow] at u
  exact dvd_trans (pow_dvd_pow_of_dvd (image_variable e) d) u

theorem order_iff (x : PowerSeries K) : X^d ∣ e x ↔ X^d ∣ x := by
  exact ⟨fun h => by simpa only [AlgEquiv.symm_apply_apply] using order_map e.symm h,
    order_map e⟩

def changeParameter (n : ℕ) : Rows K n →ₗ[K] Rows K n :=
  LinearMap.pi fun i => e.toLinearMap.comp (LinearMap.proj i)

theorem change_flat (x : Rows K n) (t : ℕ → ℤ) :
    FlatJet n t (fromTop (changeParameter e n x)) ↔ FlatJet n t (fromTop x) := by
  simp only [flat_dvd,fromTop,changeParameter,LinearMap.pi_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,AlgEquiv.toLinearMap_apply,order_iff]

end
end EPI.Elliptic.Binary
