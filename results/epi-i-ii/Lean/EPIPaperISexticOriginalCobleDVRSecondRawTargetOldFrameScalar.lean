import EPIPaperISexticOriginalCobleDVRSecondRawAmbientOldFrameScalar
import EPIPaperISexticOriginalCobleDVRSecondOldPhysicalOuterProductFrame
import EPIPaperISexticOriginalCobleDVRSecondGlobalNativeOldFirstReduction

/-! Actual outer insertion comparison, retaining the same structural X0 plane-cut scalar in the literal old native marked-product frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII Scheme.Modules
open EPIPaperI.CobleSecondBlowupChart
open EPI.ActualOpenModuleFrame EPI.ActualNativeSectionSubopenFrame
open EPI.ActualNativeRegularProductPullback EPI.ActualIdealTimesRegularFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev Old := OriginalCobleGluedOldArm K
private abbrev j₂ := originalCobleDVRSecondCentralOldInclusion K v ≫ originalCobleDVRSecondCentralToGlobal K v
private abbrev p₁ := originalCobleDVRFirstProjection K v
private abbrev p₀ := originalCobleGluedOldProjection K
private abbrev J := originalCobleDVRFirstMarkedExceptionalIdeal K v
private abbrev J₀ := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev I := (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker
private abbrev G := originalCobleDVRPlaneGrading K
private abbrev H (i : Fin 3) := Proj.basicOpen (G K) (MvPolynomial.X i : MvPolynomial (Fin 3) (PowerSeries K))
private abbrev H₀ (i : Fin 3) := Proj.basicOpen (planeGrade K) (MvPolynomial.X i : MvPolynomial (Fin 3) K)
private abbrev P := OriginalCobleDVRSecondCentralPairIndex K v
private abbrev V (r : P K v) := (originalCobleDVRSecondGlobalPrincipalOpen K v r.U r.tg).val
private abbrev Wₐ (r : P K v) := originalCobleDVRSecondAffineOldOpen K v r.U
private abbrev W (r : P K v) := (Wₐ K v r).val
private abbrev ρ (r : P K v) := originalCobleDVRSecondAffineReduction K v r.U
private abbrev h₂ (r : P K v) := (originalCobleDVRSecondGlobalPrincipalOpen_old_g_preimage K v r).ge
private abbrev g (r : P K v) := ρ K v r r.tg.val
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

set_option maxRecDepth 1200 in
theorem original_coble_actual_raw_second_target_Xzero_frame_scalar
    (r : P K v)
    (hi : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (PowerSeries K)) ∈ G K 1)
    (hU : r.U.val ≤ (p₁ K v) ⁻¹ᵁ H K 0)
    (hW : W K v r ≤ (p₀ K) ⁻¹ᵁ H₀ K 0)
    (u : Γ(F K v,r.U.val)) (hu : IsSMulRegular Γ(F K v,r.U.val) u)
    (hu₀ : IsSMulRegular Γ(Old K,W K v r) (ρ K v r u))
    (hJ : (J K v).ideal r.U = Ideal.span (Set.singleton u))
    (hJ₀ : (J₀ K).ideal (Wₐ K v r) = Ideal.span (Set.singleton (ρ K v r u)))
    (hg : IsSMulRegular Γ(Old K,W K v r) (g K v r))
    (hΓ : (D K).ideal (Wₐ K v r) = Ideal.span (Set.singleton (g K v r))) (d q : ℕ)
    (A : OriginalCobleExtendingTargetOldInsertionData K v d q) :
    let M := originalCobleDVRSecondExtendingTarget K v d q
    let N := originalCobleOldActualExtendingProduct K d q
    let e := original_Coble_DVR_first_physical_ambient_frame K v r.U 0 hi hU u hu hJ d (2*q)
    let S := original_Coble_native_second_raw_target_section K v r.U r.tg r.domain d q e
    let a := frameIso M (V K v r) S.value S.basis
    let b := originalCobleActualOldPhysicalMarkedProductFrame K v r.U 0 hW u hu₀ hJ₀ d (2*q)
    let c := originalCobleActualOldPhysicalExtendingOuterFrame K v r d q hg hΓ b
    A.outerIso.hom.app (W K v r)
      (ambientCompatibleFrameSection ((pullback (j₂ K v)).obj M) (W K v r)
        (restrictedPulledProductFrame (j₂ K v) M (V K v r) (W K v r) (h₂ K v r) a)) =
      originalCobleActualOldXzeroFrameScalarOn K (W K v r) hW d •
        ambientCompatibleFrameSection N (W K v r) c := by
  let M := originalCobleDVRSecondExtendingTarget K v d q
  let L := originalCobleDVRSecondExtendingAmbient K v d q
  let N := originalCobleOldActualExtendingProduct K d q
  let T := originalCobleOldActualInnerProduct K d q
  let e := original_Coble_DVR_first_physical_ambient_frame K v r.U 0 hi hU u hu hJ d (2*q)
  let S := original_Coble_native_second_raw_target_section K v r.U r.tg r.domain d q e
  let a := frameIso M (V K v r) S.value S.basis
  let aL := original_Coble_native_second_raw_ambient_frame K v r.U r.tg d q e
  let b := originalCobleActualOldPhysicalMarkedProductFrame K v r.U 0 hW u hu₀ hJ₀ d (2*q)
  let c := originalCobleActualOldPhysicalExtendingOuterFrame K v r d q hg hΓ b
  let h := originalCobleOldActualAmbientProductIso K v d q A.firstIso
  let z := originalCobleDVRSecondGlobalNativeExceptionalPowerGenerator K v r.U r.tg q
  have ha : (productι ((I K v)^q) L).app (V K v r) (ambientCompatibleFrameSection M (V K v r) a) =
      z • ambientCompatibleFrameSection L (V K v r) aL :=
    (congrArg ((productι ((I K v)^q) L).app (V K v r)).hom
      (actual_section_frame_ambient_value M (V K v r) S.value S.basis)).trans S.inclusion_eq
  have hg₀ : (j₂ K v).appLE (V K v r) (W K v r) (h₂ K v r) z = (g K v r)^q :=
    original_Coble_old_native_W_generator_is_reduced_g_power K v r q
  have hb : (productι ((D K)^q) T).app (W K v r) (ambientCompatibleFrameSection N (W K v r) c) =
      (j₂ K v).appLE (V K v r) (W K v r) (h₂ K v r) z •
        ambientCompatibleFrameSection T (W K v r) b :=
    (original_Coble_actual_old_physical_extending_outer_frame_inclusion K v r d q hg hΓ b).trans
      (congrArg (fun z : Γ(Old K,W K v r) => z • ambientCompatibleFrameSection T (W K v r) b) hg₀.symm)
  have hT : h.hom.app (W K v r)
      (ambientCompatibleFrameSection ((pullback (j₂ K v)).obj L) (W K v r)
        (restrictedPulledProductFrame (j₂ K v) L (V K v r) (W K v r) (h₂ K v r) aL)) =
      originalCobleActualOldXzeroFrameScalarOn K (W K v r) hW d •
        ambientCompatibleFrameSection T (W K v r) b :=
    original_coble_actual_raw_second_ambient_Xzero_frame_scalar K v r hi hU hW u hu hu₀ hJ hJ₀ d q A
  exact actual_native_pulled_product_same_insertion_small_frame_value (j₂ K v) ((I K v)^q) ((D K)^q)
    L T A.outerIso h A.outer_same_insertion (V K v r) (W K v r) (h₂ K v r)
      a aL c b z (originalCobleActualOldXzeroFrameScalarOn K (W K v r) hW d) ha hb hT

end EPIPaperISexticProj.E0AlgebraicSpecialization
