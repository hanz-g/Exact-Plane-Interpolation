import EPIPaperISexticOriginalCobleDVRPlaneSexticActualOldCut
import EPIPaperISexticOriginalCobleDVRSecondCenterAffinePair

/-! The actual first affine section of the relative homogeneous sextic
reduces to the actual old plane section pulled back on that very old
affine. The comparison is equality of ring elements in old sections. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev Y₀ := OriginalCobleGluedOldArm K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev π := originalCobleDVRFirstProjection K v
private abbrev π₀ := originalCobleGluedOldProjection K
private abbrev c := originalCobleDVRPlaneCut K
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H := EPIPaperI.ActualPlaneChartZero.grade K
private abbrev F := originalCobleDVRPlaneGradedCut K
private abbrev X (i : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K) := MvPolynomial.X i
private abbrev D (i : Fin 3) := Proj.basicOpen (G K) (X K i)
private abbrev D₀ (i : Fin 3) := Proj.basicOpen (H K) ((F K) (X K i))
private abbrev cutLE (i : Fin 3) : D₀ K i ≤ (c K) ⁻¹ᵁ D K i := le_rfl
private abbrev f (i : Fin 3) := Proj.awayToSection (G K) (X K i) (originalCobleDVRPlaneFixedSexticFraction K i)
private abbrev f₀ (i : Fin 3) := Proj.awayToSection (H K) ((F K) (X K i))
  (originalCobleDVRPlaneOldSexticAfterExactCut K i)

theorem originalCobleDVRFirstAffine_fixed_sextic_old_preimage
    (i : Fin 3) (U : (Y K v).affineOpens) (hU : U.val ≤ (π K v) ⁻¹ᵁ D K i) :
    (originalCobleDVRSecondAffineOldOpen K v U).val ≤ (π₀ K) ⁻¹ᵁ D₀ K i := by
  let V := (originalCobleDVRSecondAffineOldOpen K v U).val
  have hV : V ≤ (j K v) ⁻¹ᵁ U.val := le_rfl
  have hA : V ≤ (j K v ≫ π K v) ⁻¹ᵁ D K i := hV.trans ((j K v).preimage_mono hU)
  have hB : V ≤ (π₀ K ≫ c K) ⁻¹ᵁ D K i :=
    hA.trans (congrArg (fun m => m ⁻¹ᵁ D K i) (originalCobleDVROldToFirst_over_plane K v)).le
  change V ≤ (π₀ K ≫ c K) ⁻¹ᵁ D K i
  exact hB

theorem originalCobleDVRFirstAffine_fixed_sextic_actual_old_reduction
    (i : Fin 3) (U : (Y K v).affineOpens) (hU : U.val ≤ (π K v) ⁻¹ᵁ D K i)
    (hOld : (originalCobleDVRSecondAffineOldOpen K v U).val ≤ (π₀ K) ⁻¹ᵁ D₀ K i) :
    originalCobleDVRSecondAffineReduction K v U ((π K v).appLE (D K i) U.val hU (f K i)) =
      (π₀ K).appLE (D₀ K i) (originalCobleDVRSecondAffineOldOpen K v U).val hOld (f₀ K i) := by
  let W := (originalCobleDVRSecondAffineOldOpen K v U).val
  have hW : W ≤ (j K v) ⁻¹ᵁ U.val := le_rfl
  have e₀ : W ≤ (j K v ≫ π K v) ⁻¹ᵁ D K i := hW.trans ((j K v).preimage_mono hU)
  have e₁ : W ≤ (π₀ K ≫ c K) ⁻¹ᵁ D K i := hOld.trans ((π₀ K).preimage_mono (cutLE K i))
  have ha : (π K v).appLE (D K i) U.val hU ≫ (j K v).app U.val =
      (j K v ≫ π K v).appLE (D K i) W e₀ := by
    have he : (j K v).app U.val = (j K v).appLE U.val W hW :=
      (j K v).app_eq_appLE
    exact (congrArg (fun z => (π K v).appLE (D K i) U.val hU ≫ z) he).trans
      (Scheme.Hom.appLE_comp_appLE (j K v) (π K v) _ _ _ hU hW)
  have hb : (c K).appLE (D K i) (D₀ K i) (cutLE K i) ≫ (π₀ K).appLE (D₀ K i) W hOld =
      (π₀ K ≫ c K).appLE (D K i) W e₁ :=
    Scheme.Hom.appLE_comp_appLE (π₀ K) (c K) _ _ _ (cutLE K i) hOld
  have hc := Scheme.Hom.congr_appLE _ (originalCobleDVROldToFirst_over_plane K v) (D K i) W e₀ e₁
  have h : (π K v).appLE (D K i) U.val hU ≫ (j K v).app U.val =
      (c K).appLE (D K i) (D₀ K i) (cutLE K i) ≫ (π₀ K).appLE (D₀ K i) W hOld :=
    ha.trans (hc.trans hb.symm)
  exact (ConcreteCategory.congr_hom h (f K i)).trans
    (congrArg ((π₀ K).appLE (D₀ K i) W hOld)
      (originalCobleDVRPlaneGradedCut_sextic_actual_sections K i))

end EPIPaperISexticProj.E0AlgebraicSpecialization
