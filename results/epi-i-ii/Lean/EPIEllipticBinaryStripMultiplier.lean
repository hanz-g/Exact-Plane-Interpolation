import EPIEllipticBinaryFundamental

/-! Solving the characteristic recursion without iterating the shift. -/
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

variable (q : 0 < h)

def jump (n : ℕ) (h : ℤ) (R : L₀ˣ) (v : ℤ) :=
  R.val ^ (v/h) * (parameter K).val ^ ((n:ℤ)*(v^2-(v%h)^2))

include q in
theorem jump_next (n : ℕ) (v : ℤ) :
    jump n h R (v+h) = R.val * (parameter K).val ^ (h*n*(2*v+h)) * jump n h R v := by
  have a := Int.add_mul_ediv_right v 1 q.ne'
  have b := Int.add_mul_emod_self_right v 1 h
  rw [one_mul] at a b
  rw [jump,jump,a,b,zpow_add₀ R.ne_zero,zpow_one,
    show (n:ℤ)*((v+h)^2-(v%h)^2) = h*n*(2*v+h) + n*(v^2-(v%h)^2) by ring,
    zpow_add₀ (parameter K).ne_zero]
  ring

theorem jump_in (n : ℕ) (v : Fin h.toNat) : jump n h R v.val = 1 := by
  have a : (v.val:ℤ) < h := by omega
  rw [jump,Int.ediv_eq_zero_of_lt (by omega) a,Int.emod_eq_of_lt (by omega) a,
    sub_self,mul_zero,zpow_zero,zpow_zero,mul_one]

end
end EPI.Elliptic.Binary
