import Mathlib.Algebra.CharZero.Infinite
import BiranIIProducts
import BiranIIExceptional

/-! Detect a total-degree bound on a plane polynomial on any open
pencil. Clearing a nonzero denominator in the second variable adds
exactly its degree, even when some line restrictions vanish. -/
namespace BiranII
open Polynomial
noncomputable section
variable {K : Type*} [Field K] {N d : ℕ}

def degreeAtMost (d : ℕ) (f : K × K → K) : Prop :=
  ∃ c : Lower K (d+1), planeValue c = f

theorem by_pencil [CharZero K] (c : Lower K N)
    (h : ∀ z : K, (planeLine 0 (z,1) c).natDegree ≤ d) :
    degreeAtMost d (planeValue c) := by
  refine ⟨truncatedJet 0 (d+1) N c,?_⟩
  funext w
  have hw : (planeLine 0 w c).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have he : layerOf K N j c = 0 := by
      apply detects_affine
      intro z
      rw [← origin_coeff]
      exact coeff_eq_zero_of_natDegree_lt ((h z).trans_lt hj)
    rw [origin_coeff,he]
    exact (valueMap K j w).map_zero
  have a := planeLine_eval 0 w c 1
  rw [one_smul,zero_add,eval_eq_sum_range' (Nat.lt_succ_of_le hw),
    ← Fin.sum_univ_eq_sum_range] at a
  refine Eq.trans ?_ a
  exact Finset.sum_congr rfl fun i _ => by
    rw [one_pow,mul_one,planeLine_coeff 0 w c (d+1) i]

theorem remove_denominator [CharZero K] {f : K × K → K} (hf : finitePlane f)
    (P : K[X]) (hp : P ≠ 0)
    (h : degreeAtMost (d+P.natDegree) (f * (fun z => P.eval z.2))) :
    degreeAtMost d f := by
  obtain ⟨N,c,rfl⟩ := hf
  obtain ⟨b,hb⟩ := h
  apply by_pencil
  intro z
  have e : planeLine (0:K × K) (z,1) c * P = planeLine 0 (z,1) b := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,planeLine_eval,planeLine_eval,hb,Pi.mul_apply]
    simp
  by_cases hz : planeLine 0 (z,1) c = 0
  · rw [hz,natDegree_zero]
    exact Nat.zero_le _
  have g := line_degree (0:K × K) (z,1) b
  rw [← e,natDegree_mul hz hp] at g
  exact Nat.le_of_add_le_add_right g

end
end BiranII
