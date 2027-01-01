import EPI.MiddleHistogram
import EPI.MomentReverse
import EPI.MomentInterlace

/-! Comparison at finitely many packed thresholds implies interlacing for arbitrary signed heights with a common translation and reflection. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line

variable {a b p x y : ℕ} {f g : ℕ → ℕ} {t : ℤ} {R T : ℕ → ℤ}

theorem positive (h : a < 4095) (u : comparePacks a b f g = true) :
    ∀ i, i < a → 1 ≤ g i := by
  unfold comparePacks at u
  simp only [Bool.and_eq_true,beq_iff_eq] at u
  have e := u.1.2
  rw [tail_count h] at e
  exact fun i k => (card_filter_eq_iff.mp (e.trans (card_range a).symm)) i (mem_range.mpr k)

theorem no_tail (e : x >>> (12*b) = 0) (w : b ≤ p) : counts x p = 0 := by
  rw [Nat.shiftRight_eq_div_pow] at e
  have z := Nat.lt_of_div_eq_zero (by positivity) e
  have g : x < 2^(12*p) := z.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 12 w))
  rw [counts,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt g,Nat.zero_mod]

theorem compareAt (u : compareAll x y b = true) (w : p < b) :
    counts x p ≤ counts y p ∧ counts y (p+1) ≤ counts x p := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [compareAll,Bool.and_eq_true,decide_eq_true_eq] at u
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ w) with h|rfl
    · exact ih u.2 h
    exact u.1

theorem allAt (u : comparePacks a b f g = true) (p : ℕ) :
    counts (pack f a) p ≤ counts (pack g a) p ∧
      counts (pack g a) (p+1) ≤ counts (pack f a) p := by
  unfold comparePacks at u
  simp only [Bool.and_eq_true,beq_iff_eq] at u
  rcases lt_or_ge p b with w|w
  · exact compareAt u.2 w
  rw [no_tail u.1.1.1 w,no_tail u.1.1.2 (p:=p+1) (by omega)]
  exact ⟨Nat.zero_le _,le_rfl⟩

theorem recount (h : a < 4095) (v : ∀ i, i < a → (f i:ℤ) = R (a-1-i)+t) (p : ℤ) :
    above R 0 a p = counts (pack f a) (p+t).toNat := by
  rw [← reflected R a p,tail_count h,above,← range_eq_Ico]
  apply congrArg card
  refine filter_congr fun i k => ?_
  have := v i (mem_range.mp k)
  omega

theorem interlace (h : a < 4095) (u : comparePacks a b f g = true)
    (r : ∀ i, i < a → (f i:ℤ) = R (a-1-i)+t)
    (s : ∀ i, i < a → (g i:ℤ) = T (a-1-i)+t) :
    Interlaces a R T := by
  apply (interlaces_iff (S:=fun i => T i-1) (fun _ _ => rfl)).mpr
  constructor
  · intro p
    rw [recount h r,recount h s]
    exact (allAt u _).1
  intro p
  have e : above (fun i => T i-1) 0 a p = above T 0 a (p+1) := by
    apply congrArg card
    exact filter_congr fun i _ => by dsimp; omega
  rw [e,recount h r,recount h s]
  rcases lt_or_ge (p+t) 0 with k|k
  · simp only [tail_count h,show (p+t).toNat = 0 by omega, Nat.zero_le,filter_true,
      card_range]
    exact (card_filter_le _ _).trans_eq (card_range _)
  rw [show (p+1+t).toNat = (p+t).toNat+1 by omega]
  exact (allAt u _).2

end One

end
end EPI.Tail.Middle
