import EPI.SexticSample
import Mathlib.Algebra.Polynomial.Div

/-! Kernel evaluation of [T^k] (1−T)^i (1+T)^(H−i).
The substitution T = 2^b is made over ℕ, with −1 represented
by 1020. The bound at 1 rules out all carries before reduction. -/
namespace EPI.Sextic.Sample
open Polynomial
set_option autoImplicit false

theorem eval_split (f : ℕ[X]) (x : ℕ) :
    f.eval x = x * f.divX.eval x + f.coeff 0 := by
  have a := congrArg (eval x) (divX_mul_X_add f)
  rw [eval_add,eval_mul,eval_X,eval_C,mul_comm] at a
  exact a.symm

theorem digit {B : ℕ} (f : ℕ[X]) (hf : f.eval 1 < B) (k : ℕ) :
    f.eval B / B^k % B = f.coeff k := by
  induction k generalizing f with
  | zero =>
    rw [eval_split f 1,one_mul] at hf
    rw [pow_zero,Nat.div_one,eval_split,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  | succ k ih =>
    rw [eval_split f 1,one_mul] at hf
    rw [pow_succ',← Nat.div_div_eq_div_mul,eval_split f B,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (show f.coeff 0 < B by omega),Nat.add_zero,
      ih f.divX (by omega),coeff_divX]

noncomputable def signed (H i : ℕ) : F[X] := (1-X)^i * (1+X)^(H-i)

def bits (H : ℕ) : ℕ := 10*H+1

def code (H i : ℕ) : ℕ :=
  let B := 2^bits H
  (1+1020*B)^i * (1+B)^(H-i)

def extract (H z k : ℕ) : ℕ := ((z >>> (bits H*k)) % (2^bits H)) % 1021

theorem extract_signed (H i k : ℕ) (hi : i ≤ H) :
    (extract H (code H i) k : F) = (signed H i).coeff k := by
  let f : ℕ[X] := (1+C 1020 * X)^i * (1+X)^(H-i)
  have e : f.eval (2^bits H) = code H i := by
    simp only [f,code,eval_mul,eval_pow,eval_add,eval_C,eval_X,eval_one]
  have bound : f.eval 1 < 2^bits H := by
    simp only [f,eval_mul,eval_pow,eval_add,eval_C,eval_X,eval_one,mul_one]
    refine lt_of_le_of_lt (Nat.mul_le_mul
      (Nat.pow_le_pow_left (show 1+1020 ≤ 2^10 by decide) i)
      (Nat.pow_le_pow_left (show 1+1 ≤ 2^10 by decide) (H-i))) ?_
    rw [← pow_add,Nat.add_sub_of_le hi,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have map : f.map (Nat.castRingHom F) = signed H i := by
    have neg : (Nat.castRingHom F) 1020 = -1 := by decide +kernel
    simp only [f,signed,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
      Polynomial.map_C,Polynomial.map_one,Polynomial.map_X,neg,map_neg,map_one,neg_mul,
      one_mul,sub_eq_add_neg]
  rw [extract,Nat.shiftRight_eq_div_pow,pow_mul,← e,digit f bound,← map,coeff_map]
  exact ZMod.natCast_mod _ _

end EPI.Sextic.Sample
