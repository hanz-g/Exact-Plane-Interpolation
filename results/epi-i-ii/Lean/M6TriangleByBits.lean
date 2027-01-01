import M6KernelSemantic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace PaperOneCertificate
open Matrix
/-- To certify a square matrix, one arbitrary left multiplier suffices: only
strict lower entries and the diagonal of its product are inspected. No PLU,
permutation assertion, or invertibility of the multiplier is required. -/
theorem det_ne_zero_of_left_triangle {k F : Type*} [Fintype k] [LinearOrder k] [Field F]
    (A C : Matrix k k F)
    (zeroBelow : ∀ i j : k, j < i → (∑ h : k, C i h*A h j)=0)
    (nonzeroDiag : ∀ i : k, (∑ h : k, C i h*A h i)≠0) : A.det≠0 := by
  have ht : (C*A).IsUpperTriangular := by
    intro i j hij
    exact zeroBelow i j hij
  have hn := ht.det_ne_zero_iff.mpr (fun i => nonzeroDiag i)
  intro ha
  exact hn (by rw [Matrix.det_mul,ha,mul_zero])
end PaperOneCertificate
namespace PaperOneM6
open Finset Matrix PaperI.M6F17 PaperOneCertificate PaperOnePacked

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private theorem foldRange (N : ℕ) (f : ℕ → ℕ) :
    (List.range N).foldl (fun s i => s+f i) 0 = ∑ i : Fin N, f i.val := by
  rw [← List.foldl_map (f := f) (g := (·+·)), ← List.sum_eq_foldl_nat]
  induction N with
  | zero => simp
  | succ n h => simp [List.range_succ, Fin.sum_univ_castSucc, h]

def w (i k : ℕ) : ℕ := (elimRows.getD i 0 >>> (5*k)) % 32
private theorem rowSumFin (i : Fin 210) :
    rowSum i.val = ∑ k : Fin 210, w i.val k.val * hasseRows.getD k.val 0 :=
  foldRange 210 _
/-- One bit per elimination multiplier digit.  Non-base-field 5-bit values
17,...,31 have their high bit and some lower bit simultaneously set. -/
private def tagMask : Nat := 389164980971641345086588680203724882390338854951516502051394520320104667386692083443288617944404241529562930646090376591278292935482520205103607715984964582076990651077928776441979615423166398735276667684264231244521770714607340094770353370422623919557775329221369315640259970801935085427734789365041652539675673633
private def badWord (r : Nat) : Nat :=
    (r >>> 4) &&& (r ||| (r >>> 1) ||| (r >>> 2) ||| (r >>> 3)) &&& tagMask
private def bad5 (a : Nat) : Bool :=
    a.testBit 4 && (a.testBit 0 || a.testBit 1 || a.testBit 2 || a.testBit 3)
set_option maxRecDepth 100000 in
private theorem tagChecked : (List.range 210).all (fun k => tagMask.testBit (5*k))=true := by rfl
private theorem patternChecked : (List.range 32).all (fun a => decide (a<17) == !(bad5 a))=true := by rfl
set_option maxRecDepth 100000 in
private theorem wordChecked : (List.range 210).all (fun i => badWord (elimRows.getD i 0)==0)=true := by rfl
private theorem lowBits (r k j : Nat) (hj : j<5) :
    (((r >>> (5*k))%32).testBit j) = r.testBit (5*k+j) := by
  change (((r >>> (5*k))%(2^5)).testBit j) = _
  simp only [Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,Nat.testBit_shiftRight]
private theorem wb (i k : Fin 210) : w i.val k.val ≤ 16 := by
  let r := elimRows.getD i.val 0
  have hm := (List.all_eq_true (l:=List.range 210) (p:=fun k => tagMask.testBit (5*k))).mp tagChecked k.val (List.mem_range.mpr k.isLt)
  have hn : badWord r = 0 := beq_iff_eq.mp ((List.all_eq_true (l:=List.range 210) (p:=fun i => badWord (elimRows.getD i 0)==0)).mp wordChecked i.val (List.mem_range.mpr i.isLt))
  have hb := congrArg (fun a : Nat => a.testBit (5*k.val)) hn
  simp only [badWord,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,hm,Bool.and_true,Nat.zero_testBit] at hb
  have hu : w i.val k.val < 32 := Nat.mod_lt _ (by decide)
  have fin := beq_iff_eq.mp ((List.all_eq_true (l:=List.range 32) (p:=fun a => decide (a<17)== !(bad5 a))).mp patternChecked (w i.val k.val) (List.mem_range.mpr hu))
  have hz : bad5 (w i.val k.val) = false := by
    change bad5 ((r >>> (5*k.val))%32) = false
    simp only [bad5,lowBits r k.val 0 (by decide),lowBits r k.val 1 (by decide),lowBits r k.val 2 (by decide),lowBits r k.val 3 (by decide),lowBits r k.val 4 (by decide),Nat.add_zero]
    simpa only [Nat.add_comm 4 (5*k.val),Nat.add_comm 3 (5*k.val),Nat.add_comm 2 (5*k.val),Nat.add_comm 1 (5*k.val)] using hb
  have strict : w i.val k.val < 17 := of_decide_eq_true (fin.trans (by rw [hz]; rfl))
  omega

/-- Remaining *single* geometric-data obligation once finite arithmetic passes:
the stored Hasse-row word at every index is the encoding of the actual Hasse row,
with the finSigma degree order and original marked integral coordinates unchanged. -/
def WordsAgree (A : Matrix (Fin 210) (Fin 210) (ZMod 17)) := ∀ k : Fin 210, hasseRows.getD k.val 0 =
  encode 65536 (fun j : Fin 210 => (A k j).val)
theorem determinant_of_words (A : Matrix (Fin 210) (Fin 210) (ZMod 17)) (h : WordsAgree A) : A.det ≠ 0 := by
  let C : Matrix (Fin 210) (Fin 210) (ZMod 17) := fun i k => w i.val k.val
  have entry (i j : Fin 210) : ((C * A) i j).val = digit (rowSum i.val) j.val := by
    have bd (j : Fin 210) : (∑ k : Fin 210, w i.val k.val * (A k j).val) < 65536 := by
      have hb : (∑ k : Fin 210, w i.val k.val * (A k j).val) ≤
           ∑ _ : Fin 210, 16*16 := Finset.sum_le_sum (fun k _ => Nat.mul_le_mul
             (wb i k) (Nat.le_of_lt_succ (ZMod.val_lt _)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
      omega
    have natentry : (↑(∑ k : Fin 210, w i.val k.val * (A k j).val) : ZMod 17) =
        (C*A) i j := by
      rw [Matrix.mul_apply,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      change ((w i.val k.val * (A k j).val : ℕ) : ZMod 17) = (w i.val k.val : ZMod 17) * A k j
      rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    have rowid : rowSum i.val = ∑ k : Fin 210, w i.val k.val *
        encode 65536 (fun l : Fin 210 => (A k l).val) := by
      rw [rowSumFin]
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (fun a : ℕ => w i.val k.val * a) (h k)
    rw [← natentry,ZMod.val_natCast,rowid]
    exact (packedDot16 (fun k : Fin 210 => w i.val k.val)
      (fun k j : Fin 210 => (A k j).val) bd j).symm
  apply det_ne_zero_of_left_triangle A C
  · intro i j hij
    apply (ZMod.val_eq_zero _).mp
    change ((C * A) i j).val = 0
    rw [entry]
    have hrow := (Bool.and_eq_true_iff (x := (List.range i.val).all (fun t => digit (rowSum i.val) t == 0)) (y := !(digit (rowSum i.val) i.val == 0))).mp (actualAllRows i)
    exact beq_iff_eq.mp ((List.all_eq_true (l := List.range i.val) (p := fun t => digit (rowSum i.val) t == 0)).mp hrow.1 j.val (List.mem_range.mpr hij))
  · intro i he
    have z : digit (rowSum i.val) i.val = 0 := by
      rw [← entry]
      exact (ZMod.val_eq_zero _).mpr he
    have hrow := (Bool.and_eq_true_iff (x := (List.range i.val).all (fun t => digit (rowSum i.val) t == 0)) (y := !(digit (rowSum i.val) i.val == 0))).mp (actualAllRows i)
    simp [z] at hrow

end PaperOneM6
