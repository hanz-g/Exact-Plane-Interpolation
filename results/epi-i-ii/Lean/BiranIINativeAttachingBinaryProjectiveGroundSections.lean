import BiranIINativeAttachingBinaryProjectiveForms
import BiranIINativeIsoGroundGlobalSections
import EPIPaperISexticOriginalVeroneseGradedCodimension

/-! Exact native global sections on the canonical original attaching projective line, with the
actual ground action. The homogeneous form dimension reuses the independently checked generic
exponent-Sym count; no symmetric-algebra projective cohomology import. -/
namespace BiranII.NativeAttachingBinaryProjectiveGroundSections
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII.NativeAttachingBinaryProjectiveFractions BiranII.NativeAttachingBinaryProjectiveForms
open EPIPaperISexticProj
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

def actualNativeAttachingHomogeneousGroundSections (k : Type u) [Field k] (n : ℕ) :
    let P := Proj (attachingGrading k)
    let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (attachingGrading k)⟩
    attachingGrading k n ≃ₗ[k] Γ(Proj.twistingSheaf (attachingGrading k) (n : ℤ),⊤) := by
  intro P overP
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let e := AddEquiv.ofBijective
    (Proj.toTwistingSheaf (attachingGrading k) (rfl : (n : ℤ) = n) ⊤)
    ⟨actual_attaching_projective_twisting_section_injective k n,
      actual_attaching_projective_twisting_section_surjective k n⟩
  refine {toEquiv := e.toEquiv, map_add' := e.map_add, map_smul' := ?_}
  intro c F
  change Proj.toTwistingSheaf (attachingGrading k) (rfl : (n : ℤ) = n) ⊤ (c • F) =
    c • Proj.toTwistingSheaf (attachingGrading k) (rfl : (n : ℤ) = n) ⊤ F
  rw [base_smul_globalSections]
  exact (Proj.toSpecCoeff_appTop_smul_toTwistingSheaf (attachingGrading k) rfl c F).symm

theorem actual_native_attaching_projective_sections_finrank (k : Type u) [Field k] (n : ℕ) :
    let P := Proj (attachingGrading k)
    let _ : P.Over (Spec (CommRingCat.of k)) := ⟨Proj.toSpecCoeff (R := k) (attachingGrading k)⟩
    Module.finrank k Γ(Proj.twistingSheaf (attachingGrading k) (n : ℤ),⊤) = n+1 := by
  intro P overP
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  rw [← (actualNativeAttachingHomogeneousGroundSections k n).finrank_eq]
  change Module.finrank k ↥(MvPolynomial.homogeneousSubmodule AttachingLabels k n) = n+1
  have hcard : Fintype.card AttachingLabels = 2 := by decide
  rw [literalHomogeneousFinrank,hcard]
  have h : 2+n-1 = n+1 := by omega
  rw [h,Nat.choose_symm_add,Nat.choose_one_right]

end
end BiranII.NativeAttachingBinaryProjectiveGroundSections
