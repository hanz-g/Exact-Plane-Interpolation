import EPIEllipticBinaryGaussianParity
import EPIEllipticBinarySummableLaurent

/-! Both theta coordinates converge at every nonzero Laurent point of arbitrary valuation. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {Y : (LaurentSeries K)ˣ} {r : ℤ} {u : ℤ → LaurentSeries K}


def fibreTerm (t : ℕ) (Y : L₀ˣ) (a d : ℤ) :=
  (Y.val ^ d) * includePS K (atom K t a d)

theorem fibre_order (t : ℕ) (Y : L₀ˣ) {a d : ℤ} (e : Even (d-a)) :
    fibreTerm t Y a d ≠ 0 ∧
    (fibreTerm t Y a d).order = gaussValue t Y.val.order d := by
  rw [fibreTerm,atom,ite_eq_left e,gaussian]
  have p := zpow_ne_zero d Y.ne_zero
  have q := zpow_ne_zero ((t:ℤ)*d^2) (parameter K).ne_zero
  refine ⟨mul_ne_zero p q,?_⟩
  rw [HahnSeries.order_mul p q,order_power,order_power,order_parameter,mul_one,gaussValue,add_comm,mul_comm d]

theorem fibre_supported (u : fibreTerm t Y a b ≠ 0) : Even (b-a) := by
  by_contra e
  exact u (by rw [fibreTerm,atom_parity t a b e,map_zero,mul_zero])

theorem fibre_summable (q : 0 < t) (Y : L₀ˣ) (a : ℤ) : Summable (fibreTerm t Y a) := by
  apply summable_by_order
  intro H
  apply (gaussian_finite q Y.val.order H).subset
  rintro d ⟨u,h⟩
  rw [(fibre_order t Y (fibre_supported u)).2] at h
  exact h

end
end EPI.Elliptic.Binary
