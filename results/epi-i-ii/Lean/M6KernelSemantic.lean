import M6F17ClosedCheck
import Mathlib.Algebra.BigOperators.Fin

namespace PaperI.M6F17
theorem actualAllRows (i : Fin 210) : rowChecks i.val = true := by
  let v : Nat := expectedSum.getD i.val 0
  let z : Bool := (List.range i.val).all (fun j => digit v j == 0) && !(digit v i.val == 0)
  have hi : checkAgainst i.val = true :=
    (List.all_eq_true (l := List.range 210) (p := checkAgainst)).mp checked i.val (List.mem_range.mpr i.isLt)
  have hh : (rowSum i.val == v) = true ∧ z = true :=
    (Bool.and_eq_true_iff (x := (rowSum i.val == v)) (y := z)).mp hi
  have eqv : rowSum i.val = v := beq_iff_eq.mp hh.1
  change ((List.range i.val).all (fun j => digit (rowSum i.val) j == 0) && !(digit (rowSum i.val) i.val == 0)) = true
  rw [eqv]
  exact hh.2
end PaperI.M6F17
namespace PaperOnePacked
open Finset
/- A carry-free encoding for all columns of a fixed-size matrix row. -/
def encode (b : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _+1, f => f 0 + b * encode b (fun i => f i.succ)

theorem extract {b n : ℕ} (hb : 0 < b) (f : Fin n → ℕ)
    (h : ∀ i, f i < b) (i : Fin n) : encode b f / b^i.val % b = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [encode] using Nat.mod_eq_of_lt (h 0)
    · change (f 0 + b * encode b (fun k => f k.succ)) / b^(j.val+1) % b = _
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (h 0), Nat.zero_add]
      exact ih (fun k => f k.succ) (fun k => h k.succ) j

theorem weighted {b n : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → ℕ) (a : ι → Fin n → ℕ) :
    encode b (fun j => ∑ h : ι, v h * a h j) = ∑ h : ι, v h * encode b (a h) := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    simp only [encode, Nat.mul_add, Finset.sum_add_distrib]
    rw [ih (fun h (j : Fin n) => a h j.succ), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    ac_rfl

theorem packedDot {b n : ℕ} {ι : Type*} [Fintype ι] (hb : 0 < b)
    (v : ι → ℕ) (a : ι → Fin n → ℕ) (bd : ∀ j, (∑ h : ι, v h * a h j) < b) (j : Fin n) :
    (∑ h : ι, v h * encode b (a h)) / b^j.val % b = ∑ h : ι, v h * a h j := by
  rw [← weighted]
  exact extract hb _ bd j

theorem packedDot16 {n : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → ℕ) (a : ι → Fin n → ℕ) (bd : ∀ j, (∑ h : ι, v h * a h j) < 65536)
    (j : Fin n) :
    (((∑ h : ι, v h * encode 65536 (a h)) >>> (16*j.val)) % 65536) % 17 =
      (∑ h : ι, v h * a h j) % 17 := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  exact congrArg (· % 17) (packedDot (b := 65536) (by decide) v a bd j)
end PaperOnePacked
