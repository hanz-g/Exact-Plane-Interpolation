import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring

/-! Algebraic factorization of a nondegenerate binary quadratic, with
a nonzero determinant of the two linear-factor coefficient rows. This
asserts no choice of ordering of the original normalization branches. -/
noncomputable section
namespace EPIPaperISexticProj

universe u v
variable {K : Type u} [Field K]

theorem literalBinaryQuadratic_factor_coefficients [CharZero K] [IsAlgClosed K]
    (A B C : K) (hD : B^2-4*A*C ≠ 0) :
    ∃ α β γ δ : K, α*γ = A ∧ α*δ+β*γ = B ∧ β*δ = C ∧ α*δ-β*γ ≠ 0 := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := by
      intro hz
      apply hD
      rw [hA, hz]
      ring
    refine ⟨0, 1, B, C, ?_, ?_, ?_, ?_⟩
    · rw [zero_mul, hA]
    · rw [zero_mul, one_mul, zero_add]
    · exact one_mul C
    · simpa only [zero_mul, one_mul, zero_sub] using (neg_ne_zero.mpr hB)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (B^2-4*A*C) (n := 2) (by decide)
    have hs₀ : s ≠ 0 := by
      intro hz
      apply hD
      calc
        B^2-4*A*C = s^2 := hs.symm
        _ = 0 := by simp [hz]
    let p : K := (B+s)/2
    let r : K := (B-s)/2
    have hr : A*(r/A) = r := by
      rw [mul_comm, div_mul_cancel₀ _ hA]
    have hp : p*r = A*C := by
      change ((B+s)/2)*((B-s)/2) = A*C
      calc
        _ = (B^2-s^2)/4 := by ring
        _ = _ := by rw [hs]; ring
    refine ⟨A, p, 1, r/A, mul_one A, ?_, ?_, ?_⟩
    · rw [hr, mul_one]
      change (B-s)/2+(B+s)/2 = B
      ring
    · calc
        p*(r/A) = (p*r)/A := (mul_div_assoc p r A).symm
        _ = (A*C)/A := congrArg (fun x : K => x/A) hp
        _ = C := by
          rw [mul_comm A C]
          exact mul_div_cancel_right₀ C hA
    · rw [hr, mul_one]
      have h : r-p = -s := by
        change (B-s)/2-(B+s)/2 = -s
        ring
      rw [h]
      exact neg_ne_zero.mpr hs₀

theorem literalBinaryQuadratic_factor_readback {S : Type v} [CommRing S] (c : K →+* S)
    (A B C α β γ δ : K) (hA : α*γ = A) (hB : α*δ+β*γ = B) (hC : β*δ = C)
    (x y : S) :
    c A*x^2+c B*x*y+c C*y^2 = (c α*x+c β*y)*(c γ*x+c δ*y) := by
  rw [← hA, ← hB, ← hC]
  simp only [map_add, map_mul]
  ring

end EPIPaperISexticProj
