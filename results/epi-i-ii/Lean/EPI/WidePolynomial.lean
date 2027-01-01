import EPI.WideBits

/-! A truncated polynomial algebra in natural-number slots. Coefficients
at or above the cutoff are unrestricted. Carry control is proved on
the initial segment only, so it survives repeated products. -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
variable {n a b k : ℕ} {p q : F[X]}

structure Represents (n v : ℕ) (p : F[X]) : Prop where
  bound : ∀ i < n, slot v i ≤ 4200
  correct : ∀ i < n, (slot v i : F) = p.coeff i

def read : ℕ → ℕ → ℕ[X]
  | 0, _ => 0
  | j+1, v => C (v % B) + X * read j (v / B)

theorem eval_read (n v : ℕ) : (read n v).eval B = v % B^n := by
  induction n generalizing v with
  | zero => simp [read,Nat.mod_one]
  | succ n ih =>
    rw [read,eval_add,eval_C,eval_mul,eval_X,ih]
    have t := Nat.mod_add_div (v % B^(n+1)) B
    rw [pow_succ',Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at t
    rw [pow_succ']
    exact t

theorem coeff_read (v : ℕ) (h : k < n) : (read n v).coeff k = slot v k := by
  induction n generalizing v k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [read,slot]
    | succ k =>
      rw [read,coeff_add,coeff_X_mul,coeff_C,ite_eq_right (by omega),zero_add,
        ih _ (by omega),slot,slot,pow_succ',Nat.div_div_eq_div_mul]

theorem slot_of_eval (f : ℕ[X]) (h : ∀ i ≤ k, f.coeff i < B) :
    slot (f.eval B) k = f.coeff k := by
  induction k generalizing f with
  | zero =>
    rw [slot,pow_zero,Nat.div_one,eval_split f B,Nat.mul_add_mod,Nat.mod_eq_of_lt (h _ le_rfl)]
  | succ k ih =>
    have b : ∀ i ≤ k, f.divX.coeff i < B := fun i hi => by
      rw [coeff_divX];exact h _ (Nat.succ_le_succ hi)
    rw [slot,pow_succ',← Nat.div_div_eq_div_mul,eval_split f B,Nat.mul_add_div pos,
      Nat.div_eq_of_lt (h _ (Nat.zero_le _)),Nat.add_zero]
    exact (ih f.divX b).trans coeff_divX

theorem of_eval (f : ℕ[X]) (e : f.eval B % B^n = a % B^n)
    (bd : ∀ i < n, f.coeff i < B) (he : ∀ i < n, (f.coeff i : F) = p.coeff i) :
    Represents n (clamp n a) p := by
  refine ⟨fun i h => clamp_le a h,fun i hi => ?_⟩
  rw [clamp_cast _ hi,← slot_trunc a hi,← e,slot_trunc _ hi,
      slot_of_eval f (fun j hj => bd j (hj.trans_lt hi)),he _ hi]

theorem Represents.add (ha : Represents n a p) (hb : Represents n b q) :
    Represents n (clamp n (a+b)) (p+q) := by
  apply of_eval (read n a + read n b)
  · rw [eval_add,eval_read,eval_read,← Nat.add_mod]
  · intro i hi
    rw [coeff_add,coeff_read _ hi,coeff_read _ hi]
    have h := Nat.add_le_add (ha.bound i hi) (hb.bound i hi)
    exact h.trans_lt (by decide)
  · intro i hi
    rw [coeff_add,coeff_read _ hi,coeff_read _ hi,Nat.cast_add,
        ha.correct _ hi,hb.correct _ hi,coeff_add]

theorem Represents.mul (ha : Represents n a p) (hb : Represents n b q) (hn : n ≤ 227) :
    Represents n (clamp n (a*b)) (p*q) := by
  apply of_eval (read n a * read n b)
  · rw [eval_mul,eval_read,eval_read,← Nat.mul_mod]
  · intro i hi
    rw [coeff_mul]
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (4200*4200) ?_) ?_
    rotate_left
    · rw [Finset.Nat.card_antidiagonal,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (by omega : i+1 ≤ 227)).trans_lt (by decide)
    · intro j hj
      have e := Finset.mem_antidiagonal.mp hj
      rw [coeff_read _ (by omega : j.1 < n),coeff_read _ (by omega : j.2 < n)]
      exact Nat.mul_le_mul (ha.bound _ (by omega)) (hb.bound _ (by omega))
  · intro i hi
    rw [coeff_mul,coeff_mul,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have e := Finset.mem_antidiagonal.mp hj
    rw [coeff_read _ (by omega : j.1 < n),coeff_read _ (by omega : j.2 < n),
      Nat.cast_mul,ha.correct _ (by omega),hb.correct _ (by omega)]

end
end EPI.Roster.Wide
