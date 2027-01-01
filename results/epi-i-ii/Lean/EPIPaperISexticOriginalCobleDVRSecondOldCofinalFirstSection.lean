import EPIPaperISexticOriginalCobleDVRSecondFirstExceptionalOnOld

/-! On an arbitrary smaller actual open of the second total family,
old restriction of a pulled first section is precisely the
restriction of its original first-to-old affine reduction. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev S := OriginalCobleGluedOldArm K
private abbrev j := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev b := originalCobleDVROldToFirst K v
private abbrev p := originalCobleDVRSecondGlobalProjection K v

theorem original_coble_actual_old_cofinal_preimage_of_first_open
    (U : (F K v).affineOpens) (R : (X K v).Opens) (hR : R≤(p K v)⁻¹ᵁ U.val) :
    (j K v)⁻¹ᵁ R≤(originalCobleDVRSecondAffineOldOpen K v U).val := by
  change (j K v)⁻¹ᵁ R≤(b K v)⁻¹ᵁ U.val
  have h := (j K v).preimage_mono hR
  rw [← Scheme.Hom.comp_preimage,original_coble_actual_old_inclusion_to_first K v] at h
  exact h

theorem original_coble_actual_old_cofinal_first_section_reduction
    (U : (F K v).affineOpens) (R : (X K v).Opens) (hR : R≤(p K v)⁻¹ᵁ U.val)
    (s : Γ(F K v,U.val)) :
    (j K v).app R ((p K v).appLE U.val R hR s) =
      (S K).presheaf.map (homOfLE (original_coble_actual_old_cofinal_preimage_of_first_open K v U R hR)).op
        (originalCobleDVRSecondAffineReduction K v U s) := by
  let W := (j K v)⁻¹ᵁ R
  let hW : W≤(j K v)⁻¹ᵁ R := le_rfl
  let h := hW.trans ((j K v).preimage_mono hR)
  let h₀ : W≤(b K v)⁻¹ᵁ U.val := original_coble_actual_old_cofinal_preimage_of_first_open K v U R hR
  have hc := Scheme.Hom.appLE_comp_appLE (j K v) (p K v) U.val R W hR hW
  have he := Scheme.Hom.congr_appLE _ (original_coble_actual_old_inclusion_to_first K v) U.val W h h₀
  have ha := (j K v).app_eq_appLE (U := R)
  calc
    _ = (j K v).appLE R W hW ((p K v).appLE U.val R hR s) :=
      ConcreteCategory.congr_hom ha ((p K v).appLE U.val R hR s)
    _ = (b K v).appLE U.val W h₀ s := ConcreteCategory.congr_hom (hc.trans he) s
    _ = _ := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
