import EPI.MiddlePacks

/-! Packed nonnegative heights recover every upper level set. A radix of 4096 rules out all carries. Reduction modulo 4095 adds the remaining digits. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

variable {a b p : ℕ} {f g : ℕ → ℕ}

def low (f : ℕ → ℕ) (p i : ℕ) := if f i < p then 4096^(f i) else 0
def high (f : ℕ → ℕ) (p i : ℕ) := if p ≤ f i then 4096^(f i-p) else 0

theorem packed (f : ℕ → ℕ) (a p : ℕ) :
    pack f a = (∑ i ∈ range a, low f p i) + 4096^p * ∑ i ∈ range a, high f p i := by
  induction a with
  | zero => simp [pack]
  | succ a ih =>
    rw [pack,ih,Nat.one_shiftLeft,pow_mul,sum_range_succ,sum_range_succ,mul_add]
    have v : (2^12)^f a = low f p a + (4096:ℕ)^p*high f p a := by
      change (4096:ℕ)^f a = _
      by_cases c : p ≤ f a
      · rw [low,high,ite_eq_left c,ite_eq_right (not_lt.mpr c),zero_add,← pow_add,Nat.add_sub_of_le c]
      simp [low,high,c,lt_of_not_ge c]
    rw [v]
    ac_rfl

theorem tail_count (h : a < 4095) (f : ℕ → ℕ) (p : ℕ) :
    counts (pack f a) p = #{i ∈ range a | p ≤ f i} := by
  have u : (∑ i ∈ range a, low f p i) < 4096^p := by
    cases p with
    | zero => simp [low]
    | succ p =>
      have t := sum_le_card_nsmul (range a) (low f (p+1)) (4096^p) (by
        intro i _
        unfold low
        split_ifs with w
        · exact Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.zero_le _)
      rw [card_range,smul_eq_mul] at t
      rw [pow_succ']
      exact lt_of_le_of_lt t (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
  unfold counts
  rw [Nat.shiftRight_eq_div_pow,pow_mul,packed f a p]
  change ((_ + 4096^p * _) / 4096^p) % 4095 = _
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt u,zero_add,sum_nat_mod]
  have e (i : ℕ) : high f p i % 4095 = if p ≤ f i then 1 else 0 := by
    unfold high
    split_ifs
    · rw [Nat.pow_mod,show 4096%4095 = 1 by decide,one_pow]
      rfl
    rfl
  simp_rw [e]
  rw [← card_filter]
  exact Nat.mod_eq_of_lt ((card_filter_le _ _).trans_lt (by rwa [card_range]))

end One

end
end EPI.Tail.Middle
