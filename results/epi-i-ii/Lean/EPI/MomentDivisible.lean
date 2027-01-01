import EPI.MomentLine

/-! The kth moment has the common factor D(n−k) and the full jet factor. This forces vanishing below the capacity, including for k=0. -/

namespace EPI.Moment.Line
noncomputable section
set_option autoImplicit false
open Finset

open Module LinearMap Polynomial

variable {K : Type*} [Field K] {a i j k : ℕ} {e : ℤ} {L R : ℕ → ℤ}
    {q : ℕ → ℕ} {D : ℕ → K[X]}

theorem column_bound (g : Chain a L D) (x : Source K a e L R) (t : i < a)
    (u : column a e L R D i x ≠ 0) :
    ((column a e L R D i x).natDegree:ℤ) ≤ e+L (a-1)+R i := by
  rw [column_eq _ t] at u ⊢
  have f := right_ne_zero_of_mul u
  have h := (natDegree_lt_iff_degree_lt f).mpr (mem_degreeLT.mp (x ⟨i,t⟩).property)
  rw [natDegree_mul (g.nonzero i t) f,Nat.cast_add,g.degree i t]
  change (x ⟨i,t⟩).val.natDegree < (e+1+L i+R i).toNat at h
  omega

theorem row_factor (g : Chain a L D) (x : Source K a e L R) (t : k < a) :
    D (a-1-k) ∣ row a e L R D k x := by
  rw [row_eq]
  apply dvd_sum
  intro i h
  have v := mem_range.mp h
  rcases le_or_gt i (a-1-k) with w|w
  · rw [smul_eq_C_mul,column_eq _ v]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (g.nested i _ w (by omega)) _) _
  · rw [Nat.choose_eq_zero_of_lt (show a-1-i < k by omega),Nat.cast_zero,zero_smul]
    exact dvd_zero _

theorem row_vanish (g : Chain a L D) (x : ker (jets a e L R D q)) (t : k < a) {n : ℕ}
    (u : ∀ i, i < a → (column a e L R D i x.val).natDegree ≤ n)
    (y : (n:ℤ) - (e+L (a-1)) ≤ capacity (a-1) e L (fun j => q j) k) :
    row a e L R D k x.val = 0 := by
  have h : (row a e L R D k x.val).natDegree ≤ n := by
    rw [row_eq]
    exact natDegree_sum_le_of_forall_le _ _ fun i h =>
      (natDegree_smul_le ..).trans (u i (mem_range.mp h))
  have r : a-1-k < a := by omega
  have b : D (a-1-k)*X^(q k) ∣ row a e L R D k x.val :=
    (g.regular _ r).pow_right.mul_dvd (row_factor g x.val t) (jet_dvd x t)
  by_contra v
  have w := (natDegree_le_of_dvd b v).trans h
  rw [natDegree_mul (g.nonzero _ r) (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at w
  dsimp only [capacity] at y
  have := g.degree _ r
  omega

theorem row_coefficient (x : Source K a e L R) (b : ℕ) :
    (row a e L R D k x).coeff b =
    moment a (fun i => (column a e L R D i x).coeff b) k := by
  rw [row_eq,← lcoeff_apply,map_sum]
  simp only [map_smul,lcoeff_apply,smul_eq_mul,moment]

end
end EPI.Moment.Line
