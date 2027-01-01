import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Local algebra of the actual coordinate changes in Paper I Lemma 3.1.
For named local curve equation x and base parameter t, the weighted ideal
depends only on the permitted replacement x' = unit*x + t^ν*g.
Neither a geometric arc nor the graded basis is supplied by this result. -/
open scoped BigOperators

namespace EPIPaperI.ActualInitialWeightIdeals

universe u
variable {R : Type u} [CommRing R]

def initialWeightIdeal (x t : R) (ν w : ℕ) : Ideal R :=
  Ideal.span {r : R | ∃ h k : ℕ, w ≤ ν * h + k ∧ r = x ^ h * t ^ k}

theorem monomial_mem_initialWeightIdeal (x t : R) (ν w h k : ℕ)
    (hweight : w ≤ ν * h + k) :
    x ^ h * t ^ k ∈ initialWeightIdeal x t ν w :=
  Ideal.subset_span ⟨h, k, hweight, rfl⟩

theorem initialWeightIdeal_le_of_coordinate_change
    {x x' t c g : R} (ν w : ℕ) (hx : x' = c * x + t ^ ν * g) :
    initialWeightIdeal x' t ν w ≤ initialWeightIdeal x t ν w := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨h, k, hw, rfl⟩
  rw [hx, add_pow, Finset.sum_mul]
  let I := initialWeightIdeal x t ν w
  change (∑ i ∈ Finset.range (h + 1),
    ((c * x) ^ i * (t ^ ν * g) ^ (h - i) * (h.choose i : R)) * t ^ k) ∈ I
  refine Submodule.sum_mem I ?_
  intro i hi
  have hil : i ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hh : i + (h - i) = h := Nat.add_sub_of_le hil
  have he : ν * i + (ν * (h - i) + k) = ν * h + k := by
    rw [← add_assoc, ← Nat.mul_add, hh]
  have hM : x ^ i * t ^ (ν * (h - i) + k) ∈ I :=
    monomial_mem_initialWeightIdeal x t ν w i (ν * (h - i) + k) (hw.trans_eq he.symm)
  have hTerm :
      ((c * x) ^ i * (t ^ ν * g) ^ (h - i) * (h.choose i : R)) * t ^ k =
        (c ^ i * g ^ (h - i) * (h.choose i : R)) * (x ^ i * t ^ (ν * (h - i) + k)) := by
    rw [mul_pow c x, mul_pow (t ^ ν) g, ← pow_mul, pow_add t (ν * (h - i)) k]
    ring
  rw [hTerm]
  exact I.mul_mem_left _ hM

theorem initialWeightIdeal_eq_of_unit_coordinate_change
    {x x' t g : R} (u : Rˣ) (ν w : ℕ)
    (hx : x' = (u : R) * x + t ^ ν * g) :
    initialWeightIdeal x' t ν w = initialWeightIdeal x t ν w := by
  let c : R := (↑(u⁻¹) : R)
  have hc : c * (u : R) = 1 := Units.inv_mul u
  have hInv : x = c * x' + t ^ ν * (-(c * g)) := by
    have hc' : x = (c * (u : R)) * x := by rw [hc, one_mul]
    refine hc'.trans ?_
    rw [hx]
    ring
  exact le_antisymm (initialWeightIdeal_le_of_coordinate_change ν w hx)
    (initialWeightIdeal_le_of_coordinate_change ν w hInv)

/-- Both ideal conditions are unchanged on one germ, with the same t
in the two weights. No tensor-product substitution of the germ. -/
theorem simultaneous_initialWeightIdeals_eq
    {xFast xFast' xSlow xSlow' t gFast gSlow : R}
    (uFast uSlow : Rˣ) (q p wf ws : ℕ)
    (hFast : xFast' = (uFast : R) * xFast + t ^ q * gFast)
    (hSlow : xSlow' = (uSlow : R) * xSlow + t ^ p * gSlow) :
    initialWeightIdeal xFast' t q wf ⊓ initialWeightIdeal xSlow' t p ws =
      initialWeightIdeal xFast t q wf ⊓ initialWeightIdeal xSlow t p ws := by
  rw [initialWeightIdeal_eq_of_unit_coordinate_change uFast q wf hFast,
    initialWeightIdeal_eq_of_unit_coordinate_change uSlow p ws hSlow]

/-- A coefficient from the actual ideal (x,t) raises the weight of the
monomial by at least one; hence its leading coefficient is taken in
the actual special curve ring R/(x,t), not merely in an unrelated field. -/
theorem initial_monomial_coefficient_mod_curve
    {x t a b : R} (ν h k : ℕ) (hν : 0 < ν)
    (hco : a - b ∈ Ideal.span ({x, t} : Set R)) :
    a * (x ^ h * t ^ k) - b * (x ^ h * t ^ k) ∈
      initialWeightIdeal x t ν (ν * h + k + 1) := by
  let I := initialWeightIdeal x t ν (ν * h + k + 1)
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hco
  have hx : x ^ (h + 1) * t ^ k ∈ I :=
    monomial_mem_initialWeightIdeal x t ν _ (h + 1) k (by
      rw [Nat.mul_add, Nat.mul_one]
      omega)
  have ht : x ^ h * t ^ (k + 1) ∈ I :=
    monomial_mem_initialWeightIdeal x t ν _ h (k + 1) (by omega)
  have he :
      a * (x ^ h * t ^ k) - b * (x ^ h * t ^ k) =
        u * (x ^ (h + 1) * t ^ k) + v * (x ^ h * t ^ (k + 1)) := by
    rw [← sub_mul, ← huv, pow_succ x h, pow_succ t k]
    ring
  rw [he]
  exact I.add_mem (I.mul_mem_left u hx) (I.mul_mem_left v ht)

end EPIPaperI.ActualInitialWeightIdeals
