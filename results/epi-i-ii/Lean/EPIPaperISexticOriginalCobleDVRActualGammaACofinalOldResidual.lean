import EPIPaperISexticOriginalCobleDVRSecondOldCofinalFirstSection
import EPIPaperISexticOriginalCobleDVRActualGammaAOldResidualSameFrame

/-! The exact physical first old residual αF=u²g is preserved on
the old inverse image of *every* genuine smaller second-total open.
The coefficients on the right are the actual pulled first radius
and the corrected Q.s generator, not locally re-chosen generators. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev S := OriginalCobleGluedOldArm K
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev p := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev j := originalCobleDVRSecondCentralOldInclusion K (v K)≫originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev π := originalCobleGluedOldProjection K
private abbrev s (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev u (A : D K) := s K A (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev α (A : D K) := s K A A.α

theorem original_coble_actual_GammaA_cofinal_old_residual
    (A : D K) (Q : Q₀ K A) (R : (X K).Opens) (hR : R≤p K ⁻¹ᵁ (U K A).val) :
    let V := (j K)⁻¹ᵁ R
    let hV := original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K A) R hR
    let hF := hV.trans (originalCobleDVRActualGammaAOldImageInPlaneFrame K A)
    let a : Γ(S K,V) := (j K).app R ((p K).appLE (U K A).val R hR (α K A))
    let b : Γ(S K,V) := (j K).app R ((p K).appLE (U K A).val R hR (u K A))
    let c : Γ(S K,V) := (j K).app R ((p K).appLE (U K A).val R hR Q.s.val)
    a*originalCobleOldPulledSexticCoefficient K 0 V hF=b^2*c ∧ IsUnit a := by
  let V := (j K)⁻¹ᵁ R
  let hV := original_coble_actual_old_cofinal_preimage_of_first_open K (v K) (U K A) R hR
  let hF := originalCobleDVRActualGammaAOldImageInPlaneFrame K A
  let ρ := (S K).presheaf.map (homOfLE hV).op
  let red := originalCobleDVRSecondAffineReduction K (v K) (U K A)
  let a₀ := red (α K A)
  let b₀ := red (u K A)
  let c₀ := red Q.s.val
  let f₀ := originalCobleOldPulledSexticCoefficient K 0 (U₀ K A).val hF
  let f₁ := originalCobleOldPulledSexticCoefficient K 0 V (hV.trans hF)
  have hA := original_coble_actual_old_cofinal_first_section_reduction K (v K) (U K A) R hR (α K A)
  have hB := original_coble_actual_old_cofinal_first_section_reduction K (v K) (U K A) R hR (u K A)
  have hC := original_coble_actual_old_cofinal_first_section_reduction K (v K) (U K A) R hR Q.s.val
  have hF' : ρ f₀=f₁ := ConcreteCategory.congr_hom ((π K).appLE_map hF (homOfLE hV).op)
    (originalCoblePlaneHomogeneousChartCoefficient K 6 (originalCobleSexticDegreeSixNumerator K) 0)
  have hRes := original_coble_actual_GammaA_residual_in_same_old_sextic_frame K A Q
  refine ⟨?_,?_⟩
  · calc
      _ = ρ a₀ * ρ f₀ := congrArg₂ (·*·) hA hF'.symm
      _ = ρ (a₀*f₀) := (map_mul ρ.hom _ _).symm
      _ = ρ (b₀^2*c₀) := congrArg ρ.hom hRes.1
      _ = (ρ b₀)^2*ρ c₀ := (map_mul ρ.hom _ _).trans (congrArg (fun z => z*ρ c₀) (map_pow ρ.hom b₀ 2))
      _ = _ := congrArg₂ (·*·) (congrArg (·^2) hB.symm) hC.symm
  · exact hA.symm ▸ (hRes.2.1.map ρ.hom)

end EPIPaperISexticProj.E0AlgebraicSpecialization
