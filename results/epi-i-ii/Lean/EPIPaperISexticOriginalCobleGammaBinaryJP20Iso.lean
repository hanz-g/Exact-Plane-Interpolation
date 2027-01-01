import EPIPaperISexticOriginalCobleGammaJNativeALocalRange
import EPIPaperISexticOriginalCobleGammaJNativePunctureRange
import EPISchemeNativeSameIdealFromCofinalImage

/-! Actual old exceptional ideal on binary normalization is O(-20),
and its inclusion in the structure module is exactly multiplication
by the same actual homogeneous twenty-branch product. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem actual_original_Coble_binary_J_is_negative_twenty_over_structure :
    ∃ E : Proj.twistingSheaf (grade K) (-20) ≅ (originalCobleGammaBinaryOldIdeal K).sheaf,
      E.hom ≫ (originalCobleGammaBinaryOldIdeal K).sheafι = originalCobleGammaBinaryP20Multiplication K := by
  let X := Proj (grade K)
  let A := (originalCobleGammaBinaryNativeAffA K).val
  let B := originalCobleGammaBinaryP20PuncturedOpen K
  let J := originalCobleGammaBinaryOldIdeal K
  let m := originalCobleGammaBinaryP20Multiplication K
  have hCov : A ⊔ B = ⊤ :=
    (congrArg (fun V : X.Opens => V ⊔ B) (originalCobleGammaBinaryNativeAffA_open K)).trans
      (original_Coble_Gamma_binary_A_and_P20_old_punctured_cover K)
  have hJ : (originalCobleOldExceptionalIdeal K).comap (originalCobleGammaBinaryToOld K) = J :=
    (originalCobleOldExceptionalIdeal K).comap_comp (originalCobleStrictTransformIsoSource K).inv
      (originalCobleActualStrictTransformInclusion K)
  apply EPI.NativeSameIdealFromCofinalImage.native_same_ideal_iso_of_cofinal_range J m
  intro U x
  rcases (show x.val ∈ A ∨ x.val ∈ B from hCov.ge (TopologicalSpace.Opens.mem_top x.val)) with hx | hx
  · have hx' : x.val ∈ U ⊓ A := ⟨x.property,hx⟩
    obtain ⟨V,hAff,hxV,hSub⟩ := exists_isAffineOpen_mem_and_subset hx'
    let V₀ : X.affineOpens := ⟨V,hAff⟩
    have hV : V₀.val ≤ A := hSub.trans inf_le_right
    have hN : Nonempty V₀.val := ⟨⟨x.val,hxV⟩⟩
    have h := original_Coble_Gamma_J_native_range_on_affine_A K V₀ hV hN
    exact ⟨V,homOfLE (hSub.trans inf_le_left),hxV,h.1,h.2⟩
  · let V := U ⊓ B
    have h := original_Coble_Gamma_J_native_range_on_P20_puncture K V inf_le_right
    exact ⟨V,homOfLE inf_le_left,⟨x.property,hx⟩,h.1,
      h.2.trans (congrArg (fun I : X.IdealSheafData => (I.sections V : Set Γ(X,V))) hJ)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
