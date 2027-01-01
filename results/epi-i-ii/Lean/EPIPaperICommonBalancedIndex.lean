import EPI.CobleDimension
import Mathlib.Data.Nat.Sqrt

/-! The exact jet excess at any total and every balanced minimizer -/

namespace EPI.TenTotals
section
set_option autoImplicit false
open BiranII Finset
variable {d b t S T : ℕ} {q : Fin 10 → ℕ}

section
/-! An explicit balanced ten-tuple and its integral jet budget -/
def list (S : ℕ) (i : Fin 10) := S/10 + if i.val < S%10 then 1 else 0

def cost (S : ℕ) := 10*tri (S/10) + S%10*(S/10+1)

def index (d S : ℕ) : ℤ := (tri (d+1):ℤ) - cost S

theorem sum_prefix (s n : ℕ) (h : s ≤ 10) :
    (∑ i : Fin 10, if i.val < s then n else 0) = s*n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < s then n else 0)]
  rw [← sum_filter,show (range 10).filter (fun i => i < s) = range s from by
    ext i
    simp only [mem_filter,mem_range]
    omega]
  simp

theorem total (S : ℕ) : ∑ i, list S i = S := by
  unfold list
  rw [sum_add_distrib,sum_prefix _ _ (by omega)]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

theorem cost_list (S : ℕ) : jetLength (list S) = cost S := by
  have e (i : Fin 10) : tri (list S i) =
      tri (S/10) + (if i.val < S%10 then S/10+1 else 0) := by
    unfold list
    split <;> simp only [add_zero,tri_step,add_assoc]
  simp only [jetLength,e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [sum_prefix _ _ (by omega)]
  rfl

theorem index_pos : 0 < index d S ↔ cost S < tri (d+1) := by
  rw [index,sub_pos,Int.ofNat_lt]
end

section
/-! The supporting line of the triangular numbers gives the minimum in one summation -/
theorem contact (n b : ℕ) : n*(b+1) ≤ tri n + tri b := by
  have w : 0 ≤ ((n:ℤ)-b)*((n:ℤ)-b-1) := by
    rcases le_or_gt n b with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  have e : (n:ℤ)*(b+1) ≤ (tri n:ℤ)+tri b := by
    linarith only [w,Incidence.Coble.cast_tri n,Incidence.Coble.cast_tri b]
  exact_mod_cast e

theorem support (q : Fin 10 → ℕ) (b : ℕ) :
    (∑ i,q i)*(b+1) ≤ jetLength q + 10*tri b := by
  have h := sum_le_sum (s:=univ) (fun i _ => contact (q i) b)
  simpa only [← sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    jetLength] using h

theorem tight (S : ℕ) : S*(S/10+1) = cost S + 10*tri (S/10) := by
  have h := congrArg (fun n : ℕ => n*(S/10+1)) (Nat.div_add_mod S 10)
  unfold cost
  linarith only [h,tri_double (S/10)]

theorem minimum (q : Fin 10 → ℕ) : cost (∑ i,q i) ≤ jetLength q := by
  have h := support q ((∑ i,q i)/10)
  rw [tight] at h
  exact Nat.le_of_add_le_add_right h

theorem strict : StrictMono cost := by
  intro S T h
  have p := support (list T) (S/10)
  rw [total,cost_list] at p
  have q := Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos (S/10))
  rw [tight] at q
  exact Nat.lt_of_add_lt_add_right (q.trans_le p)
end

section
/-! Exact excess over the balanced cost, including all minimizers -/
def loss (b n : ℕ) : ℤ := ((n:ℤ)-b)*((n:ℤ)-b-1)

theorem loss_eval (b n : ℕ) : loss b n =
    2*((tri n:ℤ)+tri b-(n:ℤ)*(b+1)) := by
  unfold loss
  linarith only [Incidence.Coble.cast_tri n,Incidence.Coble.cast_tri b]

theorem loss_nonneg (b n : ℕ) : 0 ≤ loss b n := by
  rw [loss_eval]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast contact n b))

theorem loss_zero (b n : ℕ) : loss b n = 0 ↔ n = b ∨ n = b+1 := by
  rw [loss,mul_eq_zero]
  omega

theorem excess (h : ∑ i,q i = S) :
    ∑ i, loss (S/10) (q i) = 2*((jetLength q:ℤ)-cost S) := by
  have k := congrArg (fun i : ℕ => (i:ℤ)) (tight S)
  simp only [loss_eval,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← sum_mul,← Nat.cast_sum,jetLength,h]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at k ⊢
  linarith only [k]

theorem minimizers (h : ∑ i,q i = S) :
    jetLength q = cost S ↔ ∀ i, q i = S/10 ∨ q i = S/10+1 := by
  have z : (∑ i, loss (S/10) (q i)) = 0 ↔ ∀ i, q i = S/10 ∨ q i = S/10+1 := by
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => loss_nonneg _ _)]
    simp only [mem_univ,true_implies,loss_zero]
  rw [← z,excess h]
  omega
end

end
end EPI.TenTotals
