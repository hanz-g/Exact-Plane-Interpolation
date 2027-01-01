import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

/-! Simultaneous jets on binary forms. A square binomial evaluation matrix
is invertible on distinct degrees. The argument works whenever their images
in the field are distinct, with no division by factorials. -/
namespace EPIShared.BinaryFlag
noncomputable section
open Matrix Polynomial
set_option autoImplicit false
variable {K : Type*} [Field K] {n : ℕ}


theorem binom_step (d s : ℕ) :
    (d.choose s : K) * ((d : K) - s) = (d.choose (s+1) : K) * ((s : K)+1) := by
  by_cases h : s ≤ d
  · rw [← Nat.cast_sub h, ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.cast_mul,
      Nat.choose_succ_right_eq]
  · rw [Nat.choose_eq_zero_of_lt (by omega : d < s), Nat.choose_eq_zero_of_lt (by omega : d < s+1)]
    simp

theorem moments_zero (d : Fin n → ℕ) (hd : Function.Injective fun i => (d i : K))
    (x : Fin n → K) (hx : ∀ s < n, ∑ i, ((d i).choose s : K)*x i = 0) :
    x = 0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have ht := ih (fun i => d i.succ) (hd.comp (Fin.succ_injective n))
      (fun i => ((d i.succ : K) - d 0) * x i.succ) (by
        intro s hs
        have h : ∑ i, ((d i).choose s : K) * (((d i : K) - d 0)*x i) = 0 := by
          calc
            _ = ((s : K)+1) * ∑ i, ((d i).choose (s+1) : K)*x i +
              ((s : K) - d 0) * ∑ i, ((d i).choose s : K)*x i := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                have e := binom_step (K := K) (d i) s
                calc
                  _ = ((d i).choose s : K) * ((d i : K) - s) * x i +
                      ((s : K) - d 0) * (((d i).choose s : K) * x i) := by ring
                  _ = _ := by rw [e]; ring
            _ = 0 := by rw [hx _ (by omega), hx _ (by omega)]; ring
        simpa only [Fin.sum_univ_succ, sub_self, zero_mul, mul_zero, zero_add] using h)
    have zs (i : Fin n) : x i.succ = 0 :=
      (mul_eq_zero.mp (show ((d i.succ : K) - d 0) * x i.succ = 0 from congrFun ht i)).resolve_left
        (sub_ne_zero.mpr (hd.ne (Fin.succ_ne_zero i)))
    funext i
    refine Fin.cases ?_ zs i
    simpa [Fin.sum_univ_succ, zs] using hx 0 (Nat.zero_lt_succ n)

def flag (K : Type*) [Field K] (d : Fin n → ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun s i => ((d i).choose s.val : K)

theorem flag_det (d : Fin n → ℕ) (hd : Function.Injective fun i => (d i : K)) :
    (flag K d).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  apply sub_eq_zero.mp
  apply moments_zero d hd
  intro s hs
  have e : (flag K d) *ᵥ (x-y) = 0 := by rw [mulVec_sub, h, sub_self]
  exact congrFun e ⟨s,hs⟩

end
end EPIShared.BinaryFlag
