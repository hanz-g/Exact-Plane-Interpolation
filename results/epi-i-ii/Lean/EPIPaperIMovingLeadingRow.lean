import EPIPaperIMovingFrame

/-! Divide each row formally and read its initial value. This works with no restriction on the characteristic. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}


open PowerSeries

namespace Frame
variable (R : Frame K W H a)

def divided (i q : ℕ) (t : K) : W →ₗ[K] K :=
  ∑ j ∈ Finset.range (a+1), t^(j-q) • R.term i j

theorem divided_eq (i q : ℕ) (t : K) (w : W) :
    R.divided i q t w = ∑ j ∈ Finset.range (a+1), t^(j-q) • R.term i j w := by
  simp only [divided,LinearMap.sum_apply,LinearMap.smul_apply]

theorem polynomial (i q : ℕ) (w : W) :
    polyPath (fun t => R.divided i q t w) := by
  simp only [divided_eq]
  exact path_range _ (fun j t => t^(j-q) • R.term i j w)
    (fun _ => path_scale (path_const _) _)

theorem factor {i q : ℕ} (h : i + q ≤ a) (t : K) (w : W) :
    R.read i (R.π t w) = t^q • R.divided i q t w := by
  rw [sum_row,divided_eq,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases p : q ≤ j
  · rw [← mul_smul,← pow_add,Nat.add_sub_of_le p]
  rw [R.term_apply,ite_eq_right (by omega : ¬a-j ≤ i),smul_zero,smul_zero,smul_zero]

theorem leading {q : ℕ} (h : q ≤ a) (w : W) :
    R.divided (a-q) q 0 w = coeff 0 (R.entries q w) := by
  rw [divided_eq,Finset.sum_eq_single q]
  · rw [Nat.sub_self,pow_zero,one_smul,R.term_apply,ite_eq_left le_rfl,Nat.sub_self]
  · intro j _ n
    by_cases p : j < q
    · rw [term_apply,ite_eq_right (by omega : ¬a-j ≤ a-q),smul_zero]
    rw [zero_pow (by omega : j-q ≠ 0),zero_smul]
  exact fun b => (b (Finset.mem_range.mpr (by omega))).elim

end Frame

end
end EPI.MovingZero
