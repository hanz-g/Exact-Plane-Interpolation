import EPIPaperICobleWeightedActualCoefficientClasses
import Lean.Elab.Tactic.Omega

/-! Zero of the genuine weighted residue vector is exactly membership
in the next actual weighted ideal. This is the local induction step
used after the global degree argument on the original exceptional
curve, not a replacement for that geometric degree argument. -/
namespace EPIPaperI.CobleWeightedActualCoefficientClasses
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPIPaperI.CobleWeightedHeadCoefficient
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem homogeneousWeightLift_mem_next_of_residue_zero (U V : R) (l : ℕ) (c : ℕ → R)
    (hc : ∀ j : ℕ, 2*j ≤ l → Ideal.Quotient.mk (pairIdeal U V) (c j) = 0) :
    homogeneousWeightLift U V l c ∈ weightIdeal U V (l+1) := by
  have hz : ∀ j : ℕ, 2*j ≤ l → c j ∈ pairIdeal U V :=
    fun j hj => Ideal.Quotient.eq_zero_iff_mem.mp (hc j hj)
  clear hc
  induction l using Nat.twoStepInduction generalizing c with
  | zero =>
    simpa only [homogeneousWeightLift,pow_zero,mul_one] using
      (weight_pair_coefficient_times_U_pow U V (c 0) 0 (hz 0 (by decide)))
  | one =>
    simpa only [homogeneousWeightLift,pow_one] using
      (weight_pair_coefficient_times_U_pow U V (c 0) 1 (hz 0 (by decide)))
  | more l ih _ =>
    have hhead := weight_pair_coefficient_times_U_pow U V (c 0) (l+2) (hz 0 (by omega))
    have htail := ih (fun j => c (j+1)) (fun j hj => hz (j+1) (by omega))
    have hV : V ∈ weightIdeal U V 2 := by
      simpa only [pow_zero,pow_one,one_mul] using (weight_monomial U V 2 0 1 (by decide))
    have hmul := mul_mem_weight hV htail
    have hindex : 2 + (l+1) = (l+2)+1 := by omega
    rw [hindex] at hmul
    exact (weightIdeal U V ((l+2)+1)).add_mem hhead hmul

theorem mem_next_weight_iff_residue_vector_zero (U V : R)
    (hV : IsLeftRegular V)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({V} : Set R)) U))
    (l : ℕ) (f : R) (c : ℕ → R)
    (hf : f - homogeneousWeightLift U V l c ∈ weightIdeal U V (l+1)) :
    f ∈ weightIdeal U V (l+1) ↔
      ∀ j : Fin (l/2+1), Ideal.Quotient.mk (pairIdeal U V) (c j.val) = 0 := by
  let Q := weightIdeal U V (l+1)
  let p := homogeneousWeightLift U V l c
  have hp₁ (H : f ∈ Q) : p ∈ Q := by
    have he : f-(f-p) = p := sub_sub_cancel _ _
    exact he ▸ Q.sub_mem H hf
  have hf₁ (H : p ∈ Q) : f ∈ Q := by
    have he : (f-p)+p = f := sub_add_cancel _ _
    exact he ▸ Q.add_mem hf H
  constructor
  · intro H j
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact homogeneous_weight_residues_unique U V hV hU l c (hp₁ H) j.val (by have := j.isLt; omega)
  · intro H
    apply hf₁
    apply homogeneousWeightLift_mem_next_of_residue_zero
    intro j hj
    exact H ⟨j,by omega⟩

theorem mem_weight_of_all_lower_symbols_zero (U V : R)
    (hV : IsLeftRegular V)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({V} : Set R)) U))
    (f : R) (t : ℕ) (h₀ : f ∈ weightIdeal U V 0)
    (hv : ∀ (l : ℕ), l < t → f ∈ weightIdeal U V l →
      ∃ c : ℕ → R,
        f - homogeneousWeightLift U V l c ∈ weightIdeal U V (l+1) ∧
        ∀ j : Fin (l/2+1), Ideal.Quotient.mk (pairIdeal U V) (c j.val) = 0) :
    f ∈ weightIdeal U V t := by
  have h (l : ℕ) : l ≤ t → f ∈ weightIdeal U V l := by
    induction l with
    | zero => exact fun _ => h₀
    | succ l ih =>
      intro ht
      obtain ⟨c,hc,hz⟩ := hv l (by omega) (ih (by omega))
      exact (mem_next_weight_iff_residue_vector_zero U V hV hU l f c hc).mpr hz
  exact h t le_rfl

end
end EPIPaperI.CobleWeightedActualCoefficientClasses
