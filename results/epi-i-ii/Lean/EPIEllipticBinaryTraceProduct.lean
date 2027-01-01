import EPIEllipticBinarySigned

/-! The product law for the folded frequencies holds over any commutative ring. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R]


theorem tr_nat (x : R) (i : ℤ) (a : ℕ) :
    tr x i * tr x a = tr x (i+a) + tr x (i-a) := by
  induction a using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero]
    change tr x i * 2 = _
    ring
  | one =>
    rw [Nat.cast_one, tr_step]
    exact mul_comm _ _
  | more a b c =>
    have h := tr_step x (a+1:ℤ)
    have t := tr_step x (i+(a+1:ℤ))
    have s := tr_step x (i-(a+1:ℤ))
    rw [show (a+1:ℤ)+1 = (a:ℤ)+2 by omega,add_sub_cancel_right] at h
    rw [show i+(a+1:ℤ)+1 = i+(a+2:ℤ) by omega,show i+(a+1:ℤ)-1 = i+a by omega] at t
    rw [show i-(a+1:ℤ)-1 = i-(a+2:ℤ) by omega,show i-(a+1:ℤ)+1 = i-a by omega] at s
    push_cast at c ⊢
    linear_combination tr x i * h + x * c - b - t - s

theorem tr_mul (x : R) (i j : ℤ) : tr x i * tr x j = tr x (i+j) + tr x (i-j) := by
  have h := tr_nat x i j.natAbs
  rcases le_total 0 j with e|e
  · rwa [show (j.natAbs:ℤ) = j by omega] at h
  rwa [show (j.natAbs:ℤ) = -j by omega,tr_neg,← sub_eq_add_neg,sub_neg_eq_add,add_comm] at h

end
end EPI.Elliptic.Binary
