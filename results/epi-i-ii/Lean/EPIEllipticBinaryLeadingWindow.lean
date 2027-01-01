import EPIEllipticBinaryLeadingStrip

/-! Every coefficient of least order lies in the closed half-period, including both boundary terms. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}

theorem Base.step_order (a : Base h N (point L) A) (w : A i v ≠ 0) :
    A i.rev (v+h) ≠ 0 ∧
    (A i.rev (v+h)).order = h*n*(2*v+h) + (A i v).order := by
  rw [a.next]
  have g := zpow_ne_zero (h*n*(2*v+h)) (parameter K).ne_zero
  have m := mul_ne_zero (point L).ne_zero g
  refine ⟨mul_ne_zero m w,?_⟩
  rw [HahnSeries.order_mul m w,HahnSeries.order_mul (point L).ne_zero g,
    order_point,order_power,order_parameter,zero_add,mul_one]

theorem Base.centered (q : 0 < h) (p : 0 < n) (a : Base h N (point L) A)
    (w : A i v ≠ 0) (low : ∀ j d, A j d ≠ 0 → (A i v).order ≤ (A j d).order) :
    -h ≤ 2*v ∧ 2*v ≤ h := by
  have hp : 0 < h*n := mul_pos q (by exact_mod_cast p)
  constructor
  · obtain ⟨nz,e⟩ := a.step_order w
    have l := low _ _ nz
    rw [e] at l
    by_contra! t
    have := mul_neg_of_pos_of_neg hp (show 2*v+h < 0 by omega)
    omega
  have u : A i.rev (v-h) ≠ 0 := by
    have b := a.next i.rev (v-h)
    rw [Fin.rev_rev,sub_add_cancel] at b
    exact right_ne_zero_of_mul (b ▸ w : _ * A i.rev (v-h) ≠ 0)
  have e := (a.step_order u).2
  rw [Fin.rev_rev,sub_add_cancel] at e
  have l := low _ _ u
  by_contra! t
  have := mul_pos hp (show 0 < 2*(v-h)+h by omega)
  omega

end
end EPI.Elliptic.Binary
