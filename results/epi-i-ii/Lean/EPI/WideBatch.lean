import EPI.WideProduct

/-! A consecutive range of inverse rows. The last group may have fewer
than r entries. Every product is checked against the exact corresponding
unit vector by the original packed inverse criterion. -/
namespace EPI.Roster.Wide
open EPI.Sextic.Sample Polynomial EPI.Packed PaperOnePacked
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

def subcheck (n i S j : ℕ) :=
  let a := (S >>> (32*n*j)) % 2^(32*n)
  let d := 1 <<< (32*(i+j))
  let Q := (a-d)/1021
  (1021*Q+d == a) && ((Q &&& (ones 32 n * 4194303)) == Q)

def test (n r : ℕ) (rows : List ℕ) (i c : ℕ) : Bool :=
  let l := min r (n-i)
  let S := bundle (32*n) r l c rows
  (List.range l).all (subcheck n i S)

def sequence (f : ℕ → ℕ → Bool) (r i : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => f i c && sequence f r (i+r) cs

variable {n r i : ℕ} {rows : List ℕ}

theorem test_ok (hr : 0 < r) (hw : 10*r+10 ≤ 32*n)
    (bd : ∀ v, combine 10 v rows < 2^(32*n)) (c : ℕ) (ok : test n r rows i c = true) :
    Covered (audit layout 1021 n rows) i (min n (i+r)) := by
  intro j h₁ h₂
  let k : Fin (min r (n-i)) := ⟨j-i,by omega⟩
  have g := List.all_eq_true.mp ok k.val (List.mem_range.mpr k.isLt)
  refine ⟨lane rows.length r c k.val,?_⟩
  rw [subcheck,bundle_lane _ _ hw (min_le_left _ _) hr bd k,ones_times n _ (by decide : 0 < 32),
    ← mask_eq,show i+k.val = j from Nat.add_sub_of_le h₁] at g
  exact g

theorem sequence_ok (hr : 0 < r) (hw : 10*r+10 ≤ 32*n)
    (bd : ∀ v, combine 10 v rows < 2^(32*n)) (cs : List ℕ)
    (hn : n ≤ i+r*cs.length) (ok : sequence (test n r rows) r i cs = true) :
    Covered (audit layout 1021 n rows) i n := by
  induction cs generalizing i with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero] at hn
    intro j h₁ h₂
    omega
  | cons c cs ih =>
    rw [List.length_cons,Nat.mul_succ] at hn
    rw [sequence,Bool.and_eq_true] at ok
    intro j h₁ h₂
    by_cases h : j < i+r
    · exact test_ok hr hw bd c ok.1 j h₁ (lt_min h₂ h)
    exact ih (i := i+r) (by omega) ok.2 j (by omega) h₂

theorem combine_bound {m b : ℕ} (small : m * (1023*b) < B) (a : Fin m → Fin n → ℕ)
    (h : ∀ i j, a i j ≤ b) (c : ℕ) :
    combine 10 c (List.ofFn fun i => encode B (a i)) < 2^(32*n) := by
  rw [combine_eq,← PaperOnePacked.weighted (fun i : Fin m => Packed.weight 10 c i.val)
    a,pow_mul]
  apply encode_lt (B := B)
  intro j
  refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ (1023*b) ?_) ?_
  · intro i _
    have e : Packed.weight 10 c i.val < 2^10 := Nat.mod_lt _ (by decide)
    exact Nat.mul_le_mul (by omega) (h _ _)
  simpa only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] using small

end
end EPI.Roster.Wide
