import EPIPaperISexticOriginalCobleActualGammaABinaryPhysicalOpen
import EPIPaperISexticOriginalCobleDVRFirstPhysicalUnitCutFramePrerequisites
import EPIPaperISexticOriginalCobleDVRSecondPhysicalPrincipalContainments
import EPIPaperISexticOriginalCobleDVRSecondWBinaryHorizontalModules

/-! The physical original selected finite chart's old open lies over
X₀ and every native W principal arm over that actual first open maps
into the same original Γ_A and its binary physical open. These are
literal preimages of the original projection maps, not hypotheses. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open EPIPaperI.CobleSecondBlowupChart BiranII
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev j := originalCobleDVROldToFirst K (v K)
private abbrev p := originalCobleDVRFirstProjection K (v K)
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev σ := originalCobleDVRPlaneCut K
private abbrev H := originalCobleDVRPlane_X₀Open K
private abbrev X₀ := Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K)
private abbrev I (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev p₂ := originalCobleDVRSecondGlobalProjection K (v K)
private abbrev i := originalCobleDVRSecondCentralToGlobal K (v K)
private abbrev w := originalCobleDVRSecondGlobalWToCentral K (v K)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev g := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev E := originalCobleStrictTransformIsoSource K
private abbrev V (A : D K) := a K ⁻¹ᵁ (U₀ K A).val
private abbrev V' (A : D K) := originalCobleActualGammaABinaryPhysicalOpen K A

theorem original_Coble_actual_GammaA_old_physical_open_le_plane_Xzero (A : D K) :
    (U₀ K A).val ≤ p₀ K ⁻¹ᵁ X₀ K := by
  let h := original_Coble_DVR_unit_cut_le_plane_Xzero K (v K)
    (originalCobleActualGammaAFiniteEulerChart K).t (A.α*A.y)
  have h₀ : (j K) ⁻¹ᵁ ((p K) ⁻¹ᵁ H K) = (p₀ K) ⁻¹ᵁ X₀ K := by
    calc
      _ = (j K ≫ p K) ⁻¹ᵁ H K := (Scheme.Hom.comp_preimage (j K) (p K) (H K)).symm
      _ = (p₀ K ≫ σ K) ⁻¹ᵁ H K := congrArg (fun f : OriginalCobleGluedOldArm K ⟶ originalCobleDVRPlane K =>
        f ⁻¹ᵁ H K) (originalCobleDVROldToFirst_over_plane K (v K))
      _ = p₀ K ⁻¹ᵁ (σ K ⁻¹ᵁ H K) := Scheme.Hom.comp_preimage (p₀ K) (σ K) (H K)
      _ = _ := congrArg (fun U : (Proj (planeGrade K)).Opens => p₀ K ⁻¹ᵁ U)
        (originalCobleDVRPlaneCut_preimage_X₀ K)
  exact ((j K).preimage_mono h).trans h₀.le

theorem original_Coble_actual_W_binary_physical_open_preimage (A : D K) :
    b K ⁻¹ᵁ V' K A = g K ⁻¹ᵁ V K A := by
  let h : b K ≫ ((E K).inv ≫ a K) = g K ≫ a K := by
    change (g K ≫ (E K).hom) ≫ ((E K).inv ≫ a K) = _
    rw [Category.assoc,← Category.assoc (E K).hom (E K).inv,(E K).hom_inv_id,Category.id_comp]
  calc
    _ = (b K ≫ ((E K).inv ≫ a K)) ⁻¹ᵁ (U₀ K A).val :=
      (Scheme.Hom.comp_preimage (b K) ((E K).inv ≫ a K) (U₀ K A).val).symm
    _ = (g K ≫ a K) ⁻¹ᵁ (U₀ K A).val :=
      congrArg (fun f => f ⁻¹ᵁ (U₀ K A).val) h
    _ = _ := Scheme.Hom.comp_preimage (g K) (a K) (U₀ K A).val

theorem original_Coble_actual_W_native_arm_over_GammaA_physical (A : D K)
    (r : actualReesIndex (I K A)) :
    let T := (f K) ⁻¹ᵁ (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K A) r).val
    T ≤ g K ⁻¹ᵁ V K A ∧ T ≤ b K ⁻¹ᵁ V' K A := by
  let h := original_Coble_second_principal_chart_over_actual_first_affine K (v K) (U K A) r
  have hP : f K ≫ p₂ K = (g K ≫ a K) ≫ j K :=
    (congrArg (fun f => f ≫ p₂ K) (originalCobleDVRSecondGlobalWToCentral_over_ambient K (v K))).symm.trans
      (originalCobleDVRSecond_W_to_first_via_old_Gamma K (v K))
  have hV : f K ⁻¹ᵁ (p₂ K ⁻¹ᵁ (U K A).val) = g K ⁻¹ᵁ V K A := by
    calc
      _ = (f K ≫ p₂ K) ⁻¹ᵁ (U K A).val := (Scheme.Hom.comp_preimage (f K) (p₂ K) (U K A).val).symm
      _ = ((g K ≫ a K) ≫ j K) ⁻¹ᵁ (U K A).val := congrArg (fun f => f ⁻¹ᵁ (U K A).val) hP
      _ = (g K ≫ a K) ⁻¹ᵁ (U₀ K A).val :=
        Scheme.Hom.comp_preimage (g K ≫ a K) (j K) (U K A).val
      _ = _ := Scheme.Hom.comp_preimage (g K) (a K) (U₀ K A).val
  have h₀ := ((f K).preimage_mono h).trans hV.le
  exact ⟨h₀,h₀.trans (original_Coble_actual_W_binary_physical_open_preimage K A).ge⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
