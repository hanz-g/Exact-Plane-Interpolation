import EPI.TailGrid

/-! Compare from opposite ends of a complete rational block. No assumption on the sign of the step error. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

def drift (x z : ℝ) (q : ℕ) :=
  (∑ i ∈ range q, Int.fract (x + i*z)) - (q:ℝ)/2

variable {p q : ℕ} {x y z w : ℝ}

theorem compare (e : ∀ i ∈ range q, x + i*z ≤ y + i*w) :
    drift y w q ≤ drift x z q + q*(y-x) + (q:ℝ)*(q-1)*(w-z)/2 := by
  have l : (∑ i ∈ range q, Int.fract (y + i*w)) ≤
      ∑ i ∈ range q, (Int.fract (x + i*z) + ((y-x)+i*(w-z))) := by
    apply sum_le_sum
    intro i t
    have d : (⌊x+i*z⌋:ℝ) ≤ (⌊y+i*w⌋:ℝ) := by exact_mod_cast Int.floor_mono (e i t)
    simp only [Int.fract]
    linarith
  rw [sum_add_distrib,range_affine] at l
  unfold drift
  linarith

theorem block_step (b : Nat.Coprime p q) (h : 0 < q) (x z : ℝ) :
    |drift x z q| ≤ 1/2 + (q:ℝ)*(q-1)*|z-(p:ℝ)/q|/2 := by
  let v := (p:ℝ)/q
  let u := z-v
  have k (i) (t : i ∈ range q) : (i:ℝ) ≤ q-1 := by
    have s : (i:ℝ)+1 ≤ q := by exact_mod_cast (show i+1 ≤ q from mem_range.mp t)
    linarith
  have rat (y : ℝ) : |drift y v q| ≤ 1/2 := block_rat b h y
  change |drift x z q| ≤ 1/2+(q:ℝ)*(q-1)*|u|/2
  have g : u = z-v := rfl
  rcases le_total 0 u with a|a
  · have t : ∀ i ∈ range q, x+i*v ≤ x+i*z := fun i _ => by
      dsimp [u] at a; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) a]
    have d : ∀ i ∈ range q, x+i*z ≤ (x+(q-1)*u)+i*v := by
      intro i e
      dsimp [u] at a ⊢; nlinarith [mul_le_mul_of_nonneg_right (k i e) a]
    rw [abs_of_nonneg a,abs_le,g]
    constructor
    · have l := compare d
      have j := (abs_le.mp (rat (x+(q-1)*u))).1
      rw [g] at l j
      linarith
    · linarith [compare t,(abs_le.mp (rat x)).2]
  · have t : ∀ i ∈ range q, x+i*z ≤ x+i*v := fun i _ => by
      dsimp [u] at a; nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) i) a]
    have d : ∀ i ∈ range q, (x+(q-1)*u)+i*v ≤ x+i*z := by
      intro i e
      dsimp [u] at a ⊢; nlinarith [mul_le_mul_of_nonpos_right (k i e) a]
    rw [abs_of_nonpos a,abs_le,g]
    constructor
    · linarith [compare t,(abs_le.mp (rat x)).1]
    · have l := compare d
      have j := (abs_le.mp (rat (x+(q-1)*u))).2
      rw [g] at l j
      linarith

end
end EPI.Tail
