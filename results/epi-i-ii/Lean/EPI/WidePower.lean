import EPI.WidePolynomial

/-! Consecutive powers share their lower exponents during kernel reduction.
All products are truncated after the requested number of coefficients. -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
variable {n a : ℕ} {p : F[X]}

theorem const_lt (x : ℕ) (hx : x ≤ 4200) : Represents n x (C (x : F)) := by
  have e : x < B := hx.trans_lt (by decide)
  have h (k : ℕ) : slot x k = if k = 0 then x else 0 := by
    cases k with
    | zero => rw [slot,pow_zero,Nat.div_one,Nat.mod_eq_of_lt e,ite_eq_left rfl]
    | succ k =>
      have b := Nat.pow_le_pow_right pos (by omega : 1 ≤ k+1)
      rw [pow_one] at b
      rw [slot,Nat.div_eq_of_lt (e.trans_le b),Nat.zero_mod,ite_eq_right (by omega)]
  refine ⟨fun k _ => ?_,fun k _ => ?_⟩
  · rw [h];split <;> omega
  rw [h,coeff_C];split <;> simp

theorem const (x : ℕ) : Represents n (x % 1021) (C (x : F)) := by
  have l : x % 1021 < 1021 := Nat.mod_lt _ (by decide)
  have e := const_lt (n := n) (x%1021) (by omega)
  rwa [ZMod.natCast_mod] at e

theorem unit : Represents n 1 1 := by
  simpa only [Nat.cast_one,map_one] using const_lt (n := n) 1 (by decide)

theorem variable_X : Represents n B X := by
  have e (k : ℕ) : slot B k = if 1 = k then 1 else 0 := by
    rcases k with _|_|k
    · simp [slot]
    · rw [slot,pow_one,Nat.div_self pos,Nat.mod_eq_of_lt (by decide : 1 < B),ite_eq_left rfl]
    have h : B < B^(k+2) := by
      have b := Nat.pow_lt_pow_right (by decide : 1 < B) (by omega : 1 < k+2)
      rwa [pow_one] at b
    rw [slot,Nat.div_eq_of_lt h,Nat.zero_mod,ite_eq_right (by omega)]
  refine ⟨fun k _ => ?_,fun k _ => ?_⟩
  · rw [e];split <;> omega
  rw [e,coeff_X];split <;> simp

def power (n a : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => clamp n (a * power n a e)

theorem Represents.power (ha : Represents n a p) (hn : n ≤ 227) (e : ℕ) :
    Represents n (Wide.power n a e) (p^e) := by
  induction e with
  | zero => rw [Wide.power,pow_zero]; exact unit
  | succ e ih => rw [Wide.power,pow_succ']; exact ha.mul ih hn

end
end EPI.Roster.Wide
