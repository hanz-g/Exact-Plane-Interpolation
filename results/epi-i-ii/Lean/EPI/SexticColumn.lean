import EPI.SexticMatrix
import EPI.HasseRows

/-! Natural representatives of the actual entries. One base-2 word
encodes a whole column of the unseparated pair tests. -/
namespace EPI.Sextic.Sample
open EPI.Packed EPI.Hasse
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

def rawFactor (U : ℕ) (a : Fin 2) (s : Bool) (v k : ℕ) :=
  (anchor a s ^ v % 1021 * (multiplier a s ^ k % 1021) * (invDen a s ^ U % 1021)) % 1021

def raw (H U i j : ℕ) : Test → ℕ
  | .opposite a s r l =>
      (binom j r * binom (i+2*(j-r)) l * (1021 - anchor a s)^(i+2*(j-r)-l)) % 1021
  | .matchAt a k =>
      (extract H (code H i) k *
        (rawFactor U a false (i+2*j) k + 1021 - rawFactor U a true (i+2*j) k)) % 1021

theorem raw_small (H U i j : ℕ) (e : Test) : raw H U i j e ≤ 1020 := by
  cases e <;> exact Nat.le_pred_of_lt (Nat.mod_lt _ (by decide : 0 < 1021))

theorem raw_factor (U : ℕ) (a : Fin 2) (s : Bool) (v k : ℕ) :
    (rawFactor U a s v k : F) = factorAt U (anchor a s) v k := by
  simp only [rawFactor,factorAt,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,
    (factors_base a s).1,(factors_base a s).2,div_eq_mul_inv,inv_pow]

theorem raw_cast (H U i j : ℕ) (hi : i ≤ H) (e : Test) :
    (raw H U i j e : F) = entry H U (fun i s => anchor i s) i j e := by
  cases e with
  | opposite a s r l =>
    have ht : ∀ a s, anchor a s ≤ 1021 := by decide
    simp only [raw,entry,jet,binom_eq,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_sub (ht a s),ZMod.natCast_self,zero_sub]
  | matchAt a k =>
    have le : rawFactor U a true (i+2*j) k ≤ rawFactor U a false (i+2*j) k + 1021 := by
      have h : rawFactor U a true (i+2*j) k < 1021 := Nat.mod_lt _ (by decide)
      omega
    simp only [raw,entry,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub le,Nat.cast_add,
      ZMod.natCast_self,add_zero,raw_factor,extract_signed H i k hi]

def column (H U L B i j : ℕ) := word B ((tests U L).map (raw H U i j))

def good (H Q U L B k w : ℕ) (ij : ℕ × ℕ) : Bool :=
  decide (ij.1 ≤ H ∧ ij.2 ≤ Q ∧ (ij.1+2*ij.2)%5 = k) &&
    (w == column H U L B ij.1 ij.2)

end EPI.Sextic.Sample
