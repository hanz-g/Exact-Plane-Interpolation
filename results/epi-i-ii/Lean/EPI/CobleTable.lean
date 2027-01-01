import EPI.CobleEliminate

/-! Encode a parity pattern by ten bits. The positive-degree representatives use the first missing index for a cubic and the first mark for the quartic. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

abbrev Ten := Fin 10

def bits (m : ℕ) (i : Ten) := m.testBit i.val

theorem coding {n : ℕ} (p : Fin n → Bool) :
    ∃ m : ℕ, m < 2^n ∧ ∀ i, m.testBit i.val = p i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,h,t⟩ := ih (p ∘ Fin.succ)
    refine ⟨Nat.bit (p 0) m,?_,?_⟩
    · rw [Nat.bit_val,pow_succ]
      cases p 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    intro i
    cases i using Fin.cases
    · exact Nat.testBit_bit_zero _ _
    exact (Nat.testBit_bit_succ _ _ _).trans (t _)

theorem all_masks (p : Ten → Bool) : ∃ m, m < 1024 ∧ bits m = p := by
  obtain ⟨m,h,e⟩ := coding p
  exact ⟨m,h,funext e⟩

def size (m : ℕ) := (List.finRange 10).countP (bits m)

def deg (m : ℕ) : ℕ :=
  match size m with
  | 3 => 1
  | 6 => 2
  | 7 => 3
  | 10 => 4
  | _ => 0

def picked (m : ℕ) : Ten := ((List.finRange 10).find? fun i => !(bits m i)).getD 0

def orders (m : ℕ) (i : Ten) : ℕ :=
  (bits m i).toNat + if 3 ≤ deg m ∧ i = picked m then 2 else 0

def exception (m : ℕ) : Bool := (m == 517 || m == 265 || m == 770)

def powers (d : ℕ) : List (ℕ × ℕ) :=
  (List.range d).flatMap fun a => (List.range (d-a)).map fun b => (a,b)

abbrev RawRow := Ten × (ℕ × ℕ)

def tests (m : ℕ) : List RawRow :=
  (List.finRange 10).flatMap fun i => (powers (orders m i)).map (Prod.mk i)

def dim (m : ℕ) := BiranII.tri (deg m+1)

def rlabel (m : ℕ) (i : ℕ) : RawRow := (tests m).getD i (0,0,0)
def clabel (m : ℕ) (j : ℕ) : ℕ × ℕ := (powers (deg m+1)).getD j (0,0)

def fits (m : ℕ) : Bool :=
  test (fun i => let r := rlabel m i; let c := clabel m i
    decide (r.2.1+r.2.2 < orders m r.1) && decide (c.1+c.2 < deg m+1)) (dim m)

def shape (m : ℕ) : Bool :=
  deg m == 0 || ((tests m).length == dim m && fits m)

end
end EPI.Incidence.Coble
