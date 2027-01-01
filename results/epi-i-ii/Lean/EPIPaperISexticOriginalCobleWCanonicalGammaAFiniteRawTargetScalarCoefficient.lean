import EPIPaperISexticOriginalCobleWCanonicalGammaAFiniteRawTargetFrame
import EPIPaperISexticOriginalCobleActualWPhysicalAmbientCanonicalScalar
import EPIActualNativeRawProductFrameCoefficient

/-! The same actual canonical chosen finite-cell target frame and the raw principal target frame differ by λ_d times the literal H^d horizontal coefficient. The exceptional/radius insertion remains exactly the same. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open EPI.ActualNativeProductFrameReplacement EPI.ActualNativeFrameCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A₀ := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A₀ K)
private abbrev U₀ := originalCobleDVRSecondAffineOldOpen K (v K) (U K)
private abbrev F := originalCobleDVRFirstGlued K (v K)
private abbrev p₀ : Cell.{u} := (⟨1⟩,⟨0⟩)
private abbrev C₀ := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev j := originalCobleDVRSecondCenterAffineChart K (v K) (U K)
private abbrev g := originalCobleDVRSecondGlobalWToGamma K (v K)
private abbrev a := originalCobleActualStrictTransformInclusion K
private abbrev b := originalCobleDVRSecondWToBinaryGamma K (v K)
private abbrev V := a K ⁻¹ᵁ (U₀ K).val
private abbrev V' := originalCobleActualGammaABinaryPhysicalOpen K (A₀ K)
private abbrev T₁ := (originalCobleDVRSecondGlobalPrincipalOpen K (v K) (U K) (Q K).s).val
private abbrev π₀ := originalCobleGluedOldProjection K
private abbrev X₀ := Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K)
private abbrev S (d : ℕ) := (pullback (originalCobleDVRSecondGlobalWToCentral K (v K))).obj
  ((pullback (originalCobleDVRSecondCentralToGlobal K (v K))).obj
    (originalCobleDVRSecondExtendingAmbient K (v K) d (d/6)))
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_Coble_W_canonical_GammaA_finite_raw_target_scalar_coefficient (d : ℕ)
    (x : F K) (hx : x ∈ (U K).val)
    (hV : (U₀ K).val ≤ π₀ K ⁻¹ᵁ X₀ K) (e : C₀ K ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ j K = originalCobleGammaConormalAChart K)
    (hT₀ : (originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx).physical ≤ g K ⁻¹ᵁ V K)
    (hT' : (originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx).physical ≤ b K ⁻¹ᵁ V' K) :
    let D := originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx
    let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K (A₀ K) e he
    let H := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
    ambientCompatibleFrameSection (B K (v K) d) D.physical
      (originalCobleActualWCanonicalGammaAFiniteRawTargetFrame K d x hx) =
      ((originalCobleSecondWToK K (v K)).appLE ⊤ D.physical le_top
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d)) *
          (b K).appLE (V' K) D.physical hT' (H^d)) • ambientCompatibleFrameSection (B K (v K) d) D.physical
        (restrictNativeFrame (B K (v K) d) (homOfLE D.inCell) (originalCobleWCanonicalActualTargetFrames K d p₀)) := by
  let D := originalCobleActualWCanonicalGammaAFinitePhysicalData K d x hx
  let hZ := original_Coble_actual_GammaA_binary_physical_open_le_Z K (A₀ K) e he
  let H := (Proj (grade K)).presheaf.map (homOfLE hZ).op (originalCobleGammaFormA_Z_section K)
  let R := originalCobleActualWRawPhysicalAmbientFrame K (A₀ K) (Q K).s d (d/6) D.physical D.inNative
  let C := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K (v K) d (d/6) 1 D.physical
    (hT'.trans ((b K).preimage_mono hZ))
  let E := originalCobleActualWCanonicalGammaAFiniteRawTargetFrame K d x hx
  let r : Γ(OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K),D.physical) :=
    (originalCobleSecondWToK K (v K)).appLE ⊤ D.physical le_top
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d)) *
        (b K).appLE (V' K) D.physical hT' (H^d)
  have hA := original_Coble_actual_W_raw_physical_ambient_frame_scalar_coefficient K (A₀ K) hV e he
    (Q K).s d (d/6) D.physical D.inNative hT₀ hT'
  have hN : replaceNativeProductHorizontalFrame R C E =
      originalCobleWNativePhysicalCellFrame K (v K) (z K) d p₀ D := rfl
  have hA' : R.hom = (O D.physical.toScheme).globalSectionsSmul (D.physical.topIso.inv r) ≫ C.hom :=
    (ambientCompatibleFrameSection_hom (S K d) D.physical R).symm.trans
      ((congrArg (frameHom (S K d) D.physical) hA).trans
        ((frameHom_scalar_coefficient (S K d) D.physical (ambientCompatibleFrameSection (S K d) D.physical C) r).trans
          (congrArg ((O D.physical.toScheme).globalSectionsSmul (D.physical.topIso.inv r) ≫ ·)
            (ambientCompatibleFrameSection_hom (S K d) D.physical C))))
  have hB := actual_native_raw_product_frame_value_of_horizontal_scalar D.physical R C E r hA'
  exact hB.trans (congrArg (fun f => r • ambientCompatibleFrameSection (B K (v K) d) D.physical f)
    (hN.trans (original_Coble_W_canonical_GammaA_finite_frame_read K d x hx).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
