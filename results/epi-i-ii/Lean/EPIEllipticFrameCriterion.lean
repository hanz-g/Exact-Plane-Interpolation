import EPIEllipticFrameJet

/-! Exact coordinate invariance for any finite staircase, allowing empty rows and arbitrary truncation. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j t k : ℕ} {m : ℕ → ℤ}

variable {M : ℕ → ℕ → PowerSeries K} {x : ℕ → PowerSeries K}

theorem RowAction.invariant (f : RowAction n m M) :
    FlatJet n m (combineRows n M x) ↔ FlatJet n m x := by
  constructor
  · intro g i a k
    induction k using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      induction i using Nat.strong_induction_on with
      | ind i row =>
        intro b
        have p : ∀ u < k, ∀ j ≤ n, (u:ℤ) < m j → coeff u (x j) = 0 :=
          fun u r j y => ih u r j y
        have z : ∀ j < i, (k:ℤ) < m j → coeff k (x j) = 0 :=
          fun j r => row j r (by omega)
        exact (mul_eq_zero.mp ((f.first a b p z).symm.trans (g i a k b))).resolve_left
          (f.main i a)
  intro g i a k b
  have p : ∀ u < k, ∀ j ≤ n, (u:ℤ) < m j → coeff u (x j) = 0 :=
    fun u _ j y => g j y u
  have z : ∀ j < i, (k:ℤ) < m j → coeff k (x j) = 0 :=
    fun j r => g j (by omega) k
  rw [f.first a b p z,g i a k b,mul_zero]

theorem Frame.invariant (f : Frame n M) (s : Stair n m) :
    FlatJet n m (combineRows n M x) ↔ FlatJet n m x :=
  (f.onStair s).invariant

theorem Frame.floor_iff (f : Frame n M) {z : ℝ} (p : 0 ≤ z) (q : z ≤ 1/2)
    (a : ℤ) (o : ℕ) :
    FlatJet n (rows a z o) (combineRows n M x) ↔ FlatJet n (rows a z o) x :=
  f.invariant (rows_gentle p q n o a).stair

end
end EPI.Elliptic
