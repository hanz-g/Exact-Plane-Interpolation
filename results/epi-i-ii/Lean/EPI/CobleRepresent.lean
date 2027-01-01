import EPI.CobleParity

/-! A single formula for the five rows, starting with the bit vector and correcting one coefficient by 0 or ±2. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

def active (m : ℕ) := ((List.finRange 10).find? (bits m)).getD 0

def index (m : ℕ) := if size m = 2 then active m else picked m
def adjust (m : ℕ) : ℤ := if size m = 2 then -2 else if 3 ≤ deg m then 2 else 0
def weight (m : ℕ) (i : Ten) : ℤ := (bits m i).toNat

def rep (m : ℕ) : Div :=
  (deg m,fun i => weight m i + if i = index m then adjust m else 0)

theorem sum_weight (m : ℕ) : ∑ i, weight m i = size m := (countBits _).symm

theorem weight_square (m : ℕ) (i : Ten) : weight m i ^ 2 = weight m i := by
  unfold weight
  cases bits m i <;> simp

theorem sum_rep (m : ℕ) : (∑ i, (rep m).2 i) = (size m : ℤ) + adjust m := by
  simp [rep,sum_add_distrib,sum_weight]

theorem sum_square (m : ℕ) :
    (∑ i, (rep m).2 i ^ 2) = (size m : ℤ) + (2*weight m (index m)*adjust m + adjust m^2) := by
  have h (i : Ten) : (rep m).2 i ^ 2 = weight m i +
      if i = index m then (2*weight m i*adjust m + adjust m^2) else 0 := by
    by_cases l : i = index m
    · simp only [rep,l,ite_true,add_sq,weight_square,add_assoc]
    simp [rep,l,weight_square]
  simp [h,sum_add_distrib,sum_weight]

theorem rep_pos {m : ℕ} (d : deg m ≠ 0) (i : Ten) :
    (rep m).2 i = orders m i := by
  have a : size m ≠ 2 := fun e => d (by rw [deg,e];rfl)
  simp only [rep,index,adjust,weight,orders,a,ite_false,Nat.cast_add]
  by_cases h : 3 ≤ deg m <;> by_cases f : i = picked m <;> simp [h,f]

theorem rep_mod (m : ℕ) (i : Ten) :
    (rep m).2 i % 2 = weight m i % 2 := by
  simp only [rep,adjust]
  split_ifs <;> omega

theorem Root.pattern {a : Div} (r : Root a) {m : ℕ} (x : bits m = signBit a) :
    (size m = 2 ∨ deg m ≠ 0) ∧ (rep m).1 % 2 = a.1 % 2 ∧
    ∀ i, (rep m).2 i % 2 = a.2 i % 2 := by
  have y (i : Ten) : (rep m).2 i % 2 = a.2 i % 2 := by
    rw [rep_mod,Coble.weight,x]
    rcases Int.emod_two_eq_zero_or_one (a.2 i) with h|h <;> simp [signBit,h]
  rcases r.weight x with ⟨e,h|h|h⟩|⟨e,h|h⟩ <;>
    simp [rep,deg,h,e] <;> exact y

end
end EPI.Incidence.Coble
