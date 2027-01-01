import EPI.FiveBlocks

/-! Natural representatives for any sampled minor. The words encode
the actual denominator powers, including the sign of u and the frame. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPI.Packed EPI.Hasse PaperOnePacked

def limb (u : ℤ) (w : ℕ) (a : Fin 2) (s : Bool) (v k : ℕ) :=
  (anchor a s ^ v % 1021 * (multiplier a s ^ k % 1021) * pre u w a s) % 1021

def cell (H : ℕ) (u : ℤ) (w i j : ℕ) : Test → ℕ
  | .opposite a s r l => Sample.raw H 0 i j (.opposite a s r l)
  | .matchAt a k =>
      (extract H (code H i) k *
        (limb u w a false (i+2*j) k + 1021 - limb u w a true (i+2*j) k)) % 1021

theorem cell_small (H : ℕ) (u : ℤ) (w i j : ℕ) (e : Test) : cell H u w i j e ≤ 1020 := by
  cases e <;> exact Nat.le_pred_of_lt (Nat.mod_lt _ (by decide : 0 < 1021))

theorem limb_cast (u : ℤ) (w : ℕ) (a : Fin 2) (s : Bool) (v k : ℕ) :
    (limb u w a s v k : F) = fac u w a s v k := by
  simp only [limb,fac,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow]

theorem cell_cast (H : ℕ) (u : ℤ) (w i j : ℕ) (hi : i ≤ H) (e : Test) :
    (cell H u w i j e : F) = testEntry H u w i j e := by
  cases e with
  | opposite a s r l => exact raw_cast H 0 i j hi (.opposite a s r l)
  | matchAt a k =>
    have le : limb u w a true (i+2*j) k ≤ limb u w a false (i+2*j) k + 1021 := by
      have h : limb u w a true (i+2*j) k < 1021 := Nat.mod_lt _ (by decide)
      omega
    simp only [cell,testEntry,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_sub le,Nat.cast_add,
      ZMod.natCast_self,add_zero,limb_cast,extract_signed H i k hi]

def packed (H : ℕ) (u : ℤ) (w B : ℕ) (ts : List Test) (i j : ℕ) :=
  word B (ts.map (cell H u w i j))

def valid (H Q : ℕ) (u : ℤ) (w B k : ℕ) (ts : List Test) (r : ℕ) (ij : ℕ × ℕ) : Bool :=
  decide (ij.1 ≤ H ∧ ij.2 ≤ Q ∧ (ij.1+2*ij.2)%5 = k) &&
    (r == packed H u w B ts ij.1 ij.2)

theorem packed_eq (H : ℕ) (u : ℤ) (w B i j l : ℕ) (rs : List ℕ) :
    packed H u w B (chosen u l rs) i j = encode B ((cell H u w i j ∘ (fun r => testAt (u := u) (select u l r))) ∘ rs.get) := by
  rw [packed,chosen,List.map_map,← word_ofFn,← List.map_ofFn,List.ofFn_get]

end
end EPI.Roster.Five
