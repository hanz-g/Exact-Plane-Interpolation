import EPI.MiddleUnified

/-! The length of the actual nested jet target is the paper's floor sum. The strict boundary is justified by the denominator condition, not a genericity hypothesis. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

variable {a b p q i : ℕ} {r : Row}

theorem lattice (h : admissible a b p q) :
    (∑ k ∈ range a, (b - q*(k+1)/p)) = floors b q p p := by
  obtain ⟨_,_,_,u,c,y,_,_,z⟩ := h
  have pq : 0 < q := by omega
  have pp : 0 < p := by omega
  have f (k : ℕ) :
      b-q*(k+1)/p = ∑ i ∈ range b, if q*(k+1)/p ≤ i then 1 else 0 := by
    rw [← card_filter,show {i ∈ range b | q*(k+1)/p ≤ i} = Ico (q*(k+1)/p) b by
      ext i; simp [and_comm],Nat.card_Ico]
  simp_rw [f]
  rw [sum_comm,floors]
  refine sum_congr rfl fun i h => ?_
  have t := mem_range.mp h
  have n : ¬q ∣ p*(i+1) := by
    intro l
    have e := Nat.le_of_dvd (by omega) (c.symm.dvd_of_dvd_mul_left l)
    omega
  have e (k : ℕ) : q*(k+1)/p ≤ i ↔ k < (p*i+p)/q := by
    have w : p*(i+1) ≠ (k+1)*q := fun g => n ⟨_, g.trans (Nat.mul_comm _ _)⟩
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pp, show (k < (p*i+p)/q) ↔ k+1 ≤ (p*i+p)/q by omega,
      Nat.le_div_iff_mul_le pq,
      Nat.mul_comm q, Nat.mul_comm i.succ, ← Nat.mul_succ p i]
    change (k+1)*q < p*(i+1) ↔ (k+1)*q ≤ p*(i+1)
    omega
  have v : (p*i+p)/q ≤ a := by
    have g := Nat.mul_le_mul_left p (show i+1 ≤ b by omega)
    have w := Nat.mul_le_mul_right q (Nat.sub_le a 1)
    apply le_of_lt
    rw [Nat.div_lt_iff_lt_mul pq]
    nlinarith only [z,g,w]
  simp_rw [e]
  rw [← card_filter,show {k ∈ range a | k < (p*i+p)/q} = range ((p*i+p)/q) by
      ext k; simp only [mem_filter,mem_range]; omega,card_range]

theorem quota_sum (h : admissible r.a r.b r.p r.q) :
    ∑ k ∈ range r.a, r.quota k = floorSum r.b (speed r.p r.q) := by
  have q : 0 < r.q := by have := h.2.2.2.1; omega
  rw [sum_exact q,evaluate_eq q,← lattice h,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold Row.quota
  omega

end One

end
end EPI.Tail.Middle
