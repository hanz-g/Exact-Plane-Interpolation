import EPIPaperISexticOriginalCobleOldPhysicalPlaneCanonicalFrame
import EPIActualNativeSectionFrameRestrictionIdentity

/-! The literal actual old marked product frame and its included radius^m value. This does not assert a coefficient for a separately chosen DVR plane-cut isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualPullbackOpenFrame EPI.ActualNativeSectionSubopenFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualIdealTimesRegularFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev j := originalCobleDVROldToFirst K v
private abbrev p := originalCobleDVRFirstProjection K v
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H (i : Fin 3) := Proj.basicOpen (G K) (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev H₀ (i : Fin 3) := Proj.basicOpen (planeGrade K) (MvPolynomial.X i : MvPolynomial (Fin 3) K)
private abbrev V (U : (F K v).affineOpens) := originalCobleDVRSecondAffineOldOpen K v U
private abbrev ρ (U : (F K v).affineOpens) := originalCobleDVRSecondAffineReduction K v U
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem actual_old_radius_power_span (U : (F K v).affineOpens)
    (u : Γ(F K v,U.val)) (hJ : (J₀ K).ideal (V K v U) = Ideal.span (Set.singleton (ρ K v U u)))
    (m : ℕ) :
    ((J₀ K)^m).ideal (V K v U) = Ideal.span (Set.singleton ((ρ K v U u)^m)) := by
  change ((J₀ K).ideal (V K v U))^m = _
  rw [hJ]
  exact Ideal.span_singleton_pow (ρ K v U u) m

def originalCobleActualOldPhysicalMarkedProductFrame
    (U : (F K v).affineOpens) (i : Fin 3) (hV : (V K v U).val ≤ (p₀ K) ⁻¹ᵁ H₀ K i)
    (u : Γ(F K v,U.val)) (hu : IsSMulRegular Γ(Old K,(V K v U).val) (ρ K v U u))
    (hJ : (J₀ K).ideal (V K v U) = Ideal.span (Set.singleton (ρ K v U u))) (d m : ℕ) :
    O (V K v U).val.toScheme ≅
      (product ((J₀ K)^m) (originalCobleOldActualPulledTwist K d)).restrict (V K v U).val.ι :=
  let E := originalCobleActualOldPhysicalPlaneFrame K (V K v U).val i hV d
  let M := originalCobleOldActualPulledTwist K d
  let P := product ((J₀ K)^m) M
  let h := exists_actualIdealTimesModule_regular_frame ((J₀ K)^m) M (V K v U)
    ((ρ K v U u)^m) (IsSMulRegular.pow m hu) (actual_old_radius_power_span K v U u hJ m) E
  frameIso P (V K v U).val (Classical.choose h) (Classical.choose_spec h).2

theorem original_Coble_actual_old_physical_marked_product_frame_included_value
    (U : (F K v).affineOpens) (i : Fin 3) (hV : (V K v U).val ≤ (p₀ K) ⁻¹ᵁ H₀ K i)
    (u : Γ(F K v,U.val)) (hu : IsSMulRegular Γ(Old K,(V K v U).val) (ρ K v U u))
    (hJ : (J₀ K).ideal (V K v U) = Ideal.span (Set.singleton (ρ K v U u))) (d m : ℕ) :
    let M := originalCobleOldActualPulledTwist K d
    let P := product ((J₀ K)^m) M
    (productι ((J₀ K)^m) M).app (V K v U).val
      (ambientCompatibleFrameSection P (V K v U).val
        (originalCobleActualOldPhysicalMarkedProductFrame K v U i hV u hu hJ d m)) =
      (ρ K v U u)^m • ambientCompatibleFrameSection M (V K v U).val
        (originalCobleActualOldPhysicalPlaneFrame K (V K v U).val i hV d) := by
  let E := originalCobleActualOldPhysicalPlaneFrame K (V K v U).val i hV d
  let M := originalCobleOldActualPulledTwist K d
  let P := product ((J₀ K)^m) M
  let h := exists_actualIdealTimesModule_regular_frame ((J₀ K)^m) M (V K v U)
    ((ρ K v U u)^m) (IsSMulRegular.pow m hu) (actual_old_radius_power_span K v U u hJ m) E
  let s := Classical.choose h
  let hs := Classical.choose_spec h
  have hFrame : originalCobleActualOldPhysicalMarkedProductFrame K v U i hV u hu hJ d m =
      frameIso P (V K v U).val s hs.2 := rfl
  exact (congrArg ((productι ((J₀ K)^m) M).app (V K v U).val).hom
    ((congrArg (ambientCompatibleFrameSection P (V K v U).val) hFrame).trans
      (actual_section_frame_ambient_value P (V K v U).val s hs.2))).trans hs.1

end EPIPaperISexticProj.E0AlgebraicSpecialization
