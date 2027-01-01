import EPI.MomentLeading

/-! The two rank bounds differ by the Euler index. Reversing the same ordering exchanges zero excess and zero shortage. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

variable {lo hi mid a i l j k : ℕ} {R T : ℕ → ℤ} {p : ℤ}

def balance (a : ℕ) (R T : ℕ → ℤ) := ∑ i : Fin a, (R i.val-T i.val)

theorem ordered_sum (a : ℕ) (T : ℕ → ℤ) :
    ∑ i, ordered a T i = ∑ i : Fin a, T i.val :=
  Equiv.sum_comp (Tuple.sortDesc fun i : Fin a => T i.val) (fun i : Fin a => T i.val)

theorem Decreasing.ordered (r : Decreasing a R) (i : Fin a) :
    EPI.Moment.ordered a R i = R i.val := by
  let f := fun j : Fin a => R j.val
  have v : Antitone (f ∘ (Equiv.refl (Fin a))) :=
    fun i j x => r (show i.val ≤ j.val from x) j.isLt
  exact congrFun (Tuple.unique_antitone (Tuple.antitone_sortDesc f) v) i

theorem defect_identity (a : ℕ) (R T : ℕ → ℤ) :
    (excess a R T:ℤ) - shortage a R T = balance a R T := by
  rw [excess,shortage,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  calc
    _ = ∑ i : Fin a, (R i.val-ordered a T i) :=
      sum_congr rfl fun _ _ => by omega
    _ = _ := by rw [sum_sub_distrib,ordered_sum,balance,sum_sub_distrib]

theorem excess_zero (r : Decreasing a R) : excess a R T = 0 ↔ Dominates a R T := by
  rw [dominance_iff_sorted,excess,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [r.ordered,mem_univ,forall_const,Int.toNat_eq_zero,sub_nonpos]

theorem shortage_zero (r : Decreasing a R) : shortage a R T = 0 ↔ Dominates a T R := by
  rw [dominance_iff_sorted,shortage,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [r.ordered,mem_univ,forall_const,Int.toNat_eq_zero,sub_nonpos]

end
end EPI.Moment
