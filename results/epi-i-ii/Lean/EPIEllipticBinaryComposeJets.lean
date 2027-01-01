import EPIEllipticBinaryPolynomialParameter

/-! The same polynomial performs the change of coordinate on every entry of every row. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
open LinearMap Module
open scoped TensorProduct
variable {n d : ℕ} (e : PowerSeries K ≃ₐ[K] PowerSeries K)
variable {p : PowerSeries K}


def composeRows (P : Polynomial K) (d : ℕ) (x : Rows K n) : Rows K n :=
  fun i => ((trunc d (x i)).comp P : Polynomial K)

theorem composed_entry {P : Polynomial K} (a : SmallParam d P)
    (h : X^d ∣ e X - (P : PowerSeries K)) (x : Rows K n) (i : Fin (n+1)) :
    X^d ∣ changeParameter e n x i - composeRows P d x i := by
  obtain ⟨f,hf⟩ := a.automorphism
  have r := parameter_congr e f (hf.symm ▸ h : X^d ∣ e X - f X) (x i)
  have u : X^d ∣ x i - (trunc d (x i) : PowerSeries K) := by
    rw [X_pow_dvd_iff]
    intro j l
    rw [map_sub,coeff_coe_trunc_of_lt l,sub_self]
  have v := order_map f u
  rw [map_sub,map_polynomial f hf] at v
  have z := dvd_add r v
  rw [sub_add_sub_cancel] at z
  exact z

end
end EPI.Elliptic.Binary
