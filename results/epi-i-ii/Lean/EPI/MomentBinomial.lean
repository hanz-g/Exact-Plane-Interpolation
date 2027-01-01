import EPI.MomentSort
import Mathlib.LinearAlgebra.Vandermonde

/-! Consecutive columns of the reversed Pascal matrix against arbitrary distinct rows, including row zero. No ordering on the field is used. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

open Matrix

variable {K : Type*} [Field K] [CharZero K] {a n k j : ℕ}

theorem symmetry (n j k : ℕ) :
    n.choose j * (n-j).choose k = n.choose k * (n-k).choose j := by
  have x := Nat.choose_mul (n:=n) (show j ≤ j+k by omega)
  have y := Nat.choose_mul (n:=n) (show k ≤ j+k by omega)
  rw [Nat.add_sub_cancel_left] at x
  have z := Nat.choose_symm (show j ≤ j+k by omega)
  rw [Nat.add_sub_cancel_left] at z
  rw [Nat.add_sub_cancel,z] at y
  exact x.symm.trans y

theorem rescale (x : K) (h : j ≤ n) (k : ℕ) :
    (n.choose k:K) * ((n-k).descFactorial j * (x / n.descFactorial j)) =
      ((n-j).choose k:K)*x := by
  have v : (n.descFactorial j:K) ≠ 0 := by exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr h))
  have u : (n.choose k:K) * (n-k).descFactorial j =
      ((n-j).choose k:K)*n.descFactorial j := by
    exact_mod_cast (show n.choose k * (n-k).descFactorial j =
        (n-j).choose k*n.descFactorial j by
      rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
      linarith only [congrArg (fun t => j.factorial*t) (symmetry n j k)])
  rw [← mul_assoc,u,mul_assoc,mul_div_cancel₀ _ v]

theorem consecutive (x : Fin a → K) (u : a ≤ n+1)
    (k : Fin a → ℕ) (t : Function.Injective k) (g : ∀ i, k i ≤ n)
    (h : ∀ i, ∑ j : Fin a, ((n-j.val).choose (k i):K)*x j = 0) :
    x = 0 := by
  let w : Fin a → K := fun i => (n-k i:ℕ)
  let M := Matrix.of fun i j : Fin a => (descPochhammer K j.val).eval (w i)
  have b : M.det ≠ 0 := by
    have e : Function.Injective w := by
      intro i j z
      have f : n-k i = n-k j := Nat.cast_injective (R:=K) z
      exact t (by have := g i;have := g j; omega)
    exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde w
      (fun i => descPochhammer K i.val) (fun _ => descPochhammer_natDegree K _)
      (fun _ => monic_descPochhammer K _)).symm ▸ (Matrix.det_vandermonde_ne_zero_iff.mpr e)
  let y := fun j : Fin a => x j / (n.descFactorial j.val : K)
  have z : M *ᵥ y = 0 := by
    funext i
    simp only [mulVec,dotProduct,M,w,y,of_apply,descPochhammer_eval_eq_descFactorial,Pi.zero_apply]
    apply mul_left_cancel₀ (show (n.choose (k i):K) ≠ 0 by exact_mod_cast (Nat.choose_pos (g i)).ne')
    rw [mul_sum,mul_zero,← h i]
    exact sum_congr rfl fun j _ => rescale (x j) (by omega) _
  have r := Matrix.eq_zero_of_mulVec_eq_zero b z
  funext j
  have f : (n.descFactorial j.val:K) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (show ¬ n < j.val by omega))
  exact (div_eq_zero_iff.mp (congrFun r j)).resolve_right f

end
end EPI.Moment
