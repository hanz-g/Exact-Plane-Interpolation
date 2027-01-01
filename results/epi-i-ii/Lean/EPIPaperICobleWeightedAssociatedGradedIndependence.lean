import EPIPaperICobleWeightedHeadCoefficient
import Lean.Elab.Tactic.Omega

/-! The homogeneous (1,2)-weighted monomials are independent in the
actual successive ideals for a local regular pair. The coefficient
ring is the actual R/(U,V), not an arbitrarily chosen field. -/
namespace EPIPaperI.CobleWeightedAssociatedGradedIndependence
open EPIPaperI.CobleWeightedCartierLift EPIPaperI.CobleWeightedRegularPairDivision
open EPIPaperI.CobleWeightedHeadCoefficient
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

/-- Recursively grouped finite sum of c_j U^(ℓ−2j) V^j. -/
def homogeneousWeightLift (U V : R) : ℕ → (ℕ → R) → R
  | 0, c => c 0
  | 1, c => c 0*U
  | l+2, c => c 0*U^(l+2) + V*homogeneousWeightLift U V l (fun j => c (j+1))

theorem homogeneous_weight_residues_unique (U V : R)
    (hV : IsLeftRegular V)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({V} : Set R)) U)) (l : ℕ) :
    ∀ (c : ℕ → R), homogeneousWeightLift U V l c ∈ weightIdeal U V (l+1) →
      ∀ j : ℕ, 2*j≤l →
        c j ∈ Ideal.span ({U} : Set R) ⊔ Ideal.span ({V} : Set R) := by
  induction l using Nat.twoStepInduction with
  | zero =>
    intro c hc j hj
    have h0 : j=0 := by omega
    subst j
    apply weight_head_coefficient_mem_pair U V (c 0) 0 0 hU (Ideal.zero_mem _)
    simpa [homogeneousWeightLift] using hc
  | one =>
    intro c hc j hj
    have h0 : j=0 := by omega
    subst j
    apply weight_head_coefficient_mem_pair U V (c 0) 0 1 hU (Ideal.zero_mem _)
    simpa [homogeneousWeightLift] using hc
  | more l ih _ =>
    intro c hc j hj
    let r := homogeneousWeightLift U V l (fun j => c (j+1))
    have hc' : c 0*U^(l+2) + V*r ∈ weightIdeal U V ((l+2)+1) := hc
    have hr : V*r ∈ Ideal.span ({V} : Set R) :=
      Ideal.mem_span_singleton.mpr ⟨r,rfl⟩
    have hhead := weight_head_coefficient_mem_pair U V (c 0) (V*r) (l+2) hU hr hc'
    cases j with
    | zero => exact hhead
    | succ j =>
      have hhead' := weight_pair_coefficient_times_U_pow U V (c 0) (l+2) hhead
      have htail' := (weightIdeal U V ((l+2)+1)).sub_mem hc' hhead'
      have htail : V*r ∈ weightIdeal U V ((l+1)+2) := by
        have hindex : (l+2)+1 = (l+1)+2 := by omega
        rw [hindex] at htail'
        simpa only [add_sub_cancel_left] using htail'
      have hrec : r ∈ weightIdeal U V (l+1) :=
        (V_mul_mem_weight_add_two_iff U V hV hU (l+1) r).mp htail
      exact ih (fun b => c (b+1)) hrec j (by omega)

end
end EPIPaperI.CobleWeightedAssociatedGradedIndependence
