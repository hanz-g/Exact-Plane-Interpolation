import EPI.QuartetTarget

/-! The remaining codimension in the degree filtration and its first differences. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading
namespace Diagram

variable (v : Diagram)

theorem tail_finite (a b c d : K × K) (j : ℕ) : Module.Finite K (v.tailSpace a b c d j) := by
  by_cases t : j = 0 ∧ v.core.even = true
  · rw [tailSpace,ite_eq_left t]
    infer_instance
  · rw [tailSpace,ite_eq_right t]
    exact forms_finite _ _

theorem target_finite (a b c d : K × K) (k : ℕ) : Module.Finite K (v.target a b c d k) := by
  by_cases t : k < v.l
  · rw [target,ite_eq_left t]
    infer_instance
  · let := v.tail_finite a b c d (k-v.l)
    rw [target,ite_eq_right t,part,multiple]
    infer_instance

theorem part_rank (h : General a b c d) (j : ℕ) :
    finrank K (v.part a b c d j) + (if j = 0 then v.core.defect else 0) = v.rest j + 1 := by
  rw [part,multiple_rank (v.G_ne h j),tailSpace,Core.defect]
  by_cases hj : j = 0
  · subst j
    rw [rest_zero]
    by_cases e : v.core.even = true
    · have eq : v.core.h = 2*v.core.b := by
        generalize v.core = u at e ⊢
        cases u <;> simp [Core.h,Core.even] at e ⊢
      rw [ite_eq_left (show 0 = 0 ∧ v.core.even = true from ⟨rfl,e⟩),pencil_rank h]
      simp [e,eq]
      omega
    · rw [ite_eq_right (show ¬ (0 = 0 ∧ v.core.even = true) from fun a => e a.2),forms_rank]
      simp [e]
  · rw [ite_eq_right (show ¬ (j = 0 ∧ v.core.even = true) from fun a => hj a.1),forms_rank]
    simp [hj]

def cost (k : ℕ) : ℕ :=
  (tri v.l - tri k) + tri (v.p-(k-v.l)) + tri (v.q-(k-v.l)) +
    tri (v.r-(k-v.l)) + if k ≤ v.l then v.core.defect else 0

theorem cost_start : v.cost 0 = jetLength v.w := by
  simp [cost,v.total_length,show tri 0 = 0 from rfl]

theorem cost_low {k : ℕ} (hk : k ≤ v.l) : v.cost k + tri k = jetLength v.w := by
  have e := tri_mono hk
  rw [cost,total_length,Nat.sub_eq_zero_of_le hk,ite_eq_left hk]
  simp only [Nat.sub_zero]
  omega

theorem cost_add (j : ℕ) :
    v.cost (v.l+j) = tri (v.p-j) + tri (v.q-j) + tri (v.r-j) +
      if j = 0 then v.core.defect else 0 := by
  have le := tri_mono (Nat.le_add_right v.l j)
  simp [cost,Nat.sub_eq_zero_of_le le]

theorem cost_stop (k : ℕ) (hk : v.l + max (max v.p v.q) v.r + 1 ≤ k) : v.cost k = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show v.l ≤ k from by omega)
  rw [cost_add,Nat.sub_eq_zero_of_le (show v.p ≤ j by omega),
    Nat.sub_eq_zero_of_le (show v.q ≤ j by omega),Nat.sub_eq_zero_of_le (show v.r ≤ j by omega),
    ite_eq_right (show j ≠ 0 by omega)]
  rfl

theorem loss (k j : ℕ) : tri (k-j) = tri (k-(j+1)) + (k-j) := by
  by_cases e : k ≤ j
  · rw [Nat.sub_eq_zero_of_le e,Nat.sub_eq_zero_of_le (show k ≤ j+1 by omega),add_zero]
  · have h : k-j = k-(j+1)+1 := by omega
    conv => lhs; rw [h,tri_step]
    omega

theorem cost_step (h : General a b c d) (k : ℕ) :
    v.cost k + finrank K (v.target a b c d k) = v.cost (k+1) + (k+1) := by
  by_cases hk : k < v.l
  · rw [target,ite_eq_left hk,finrank_bot]
    have a := v.cost_low hk.le
    have b := v.cost_low (k:=k+1) hk
    rw [tri_step] at b
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
  rw [target_add,add_assoc v.l j 1,cost_add,cost_add,ite_eq_right (Nat.succ_ne_zero j),
    loss v.p j,loss v.q j,loss v.r j]
  have e := v.part_rank h j
  have d := v.split_degree j
  omega

theorem forecast (h : General a b c d) :
    Forecast v.w (sites a b c d) (v.target a b c d) v.cost :=
  ⟨v.cost_start,⟨_,v.cost_stop⟩,v.target_finite a b c d,v.inclusion h,v.cost_step h⟩

end Diagram

end
end EPI.Quartet
