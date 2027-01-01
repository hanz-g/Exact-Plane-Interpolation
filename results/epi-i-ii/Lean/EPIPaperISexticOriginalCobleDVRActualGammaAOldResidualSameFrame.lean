import EPIPaperISexticOriginalCoblePlaneSexticPowerIdealFrame
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteOldResidualReadback
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedPairExact
import EPIPaperISexticOriginalCobleDVRPlaneOldCutDenominatorTransport
import EPIPaperISexticOriginalCobleCubicSquareOldNativeCommonFrame
import EPIActualRegularPrincipalClosedAffine

/-! The old coefficient residual of the physical corrected g is
literally in the SAME F/X₀^6 frame as the original F^q insertion.
The genuine old affine carries J=(u), Γ=(g), both regular; no
independent choice of either local generator is introduced. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.IdealSheafData
open EPI.ActualRegularPrincipalClosedAffine EPI.ActualRegularPrincipalPullback
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev U₀ (A : D K) := originalCobleDVRSecondAffineOldOpen K (v K) (U K A)
private abbrev Q (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev ρ (A : D K) := originalCobleDVRSecondAffineReduction K (v K) (U K A)
private abbrev s (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev u (A : D K) := ρ K A (s K A (originalCobleDVRActualGammaAFrameNativeRadius K))
private abbrev g (A : D K) (q : Q K A) := ρ K A q.s.val
private abbrev α (A : D K) := ρ K A (s K A A.α)
private abbrev π₀ := originalCobleGluedOldProjection K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev Γ₀ := originalCobleStrictTransformIdeal K

theorem originalCobleDVRActualGammaAOldImageInPlaneFrame (A : D K) :
    (U₀ K A).val ≤ (π₀ K) ⁻¹ᵁ originalCobleCubicSquarePlaneOpen K 0 := by
  let C := originalCobleActualGammaAFiniteEulerChart K
  have hU := original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) C.t (A.α*A.y)
  have hV := originalCobleDVRFirstAffine_fixed_sextic_old_preimage K (v K) 0 (U K A) hU
  have hX : (originalCobleDVRPlaneGradedCut K) (MvPolynomial.X (0 : Fin 3)) = planeY K 0 :=
    originalCobleDVRPlaneGradedCut_coordinate K 0
  change (U₀ K A).val ≤ (π₀ K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) (planeY K 0)
  exact hV.trans (congrArg (fun x : MvPolynomial (Fin 3) K =>
    (π₀ K) ⁻¹ᵁ Proj.basicOpen (planeGrade K) x) hX).le

theorem original_coble_actual_GammaA_corrected_old_Gamma_generator
    (A : D K) (q : Q K A) :
    (Γ₀ K).ideal (U₀ K A) = Ideal.span (Set.singleton (g K A q)) ∧ IsRegular (g K A q) := by
  let R := ρ K A
  let I := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
  let Jold := (Γ₀ K).ideal (U₀ K A)
  have hmap : I.map R = Jold :=
    (congrArg (Ideal.map R) (originalCobleDVRSecondAffineCenter_comap K (v K) (U K A))).trans
      (Ideal.map_comap_of_surjective R (originalCobleDVRSecondAffineReduction_surjective K (v K) (U K A)) Jold)
  have ht : R q.t.val = 0 := by
    apply (RingHom.mem_ker).mp
    rw [q.ht,originalCobleDVRSecondAffineReduction_kernel]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hp := (original_Coble_DVR_GammaA_ordered_native_pair_exact K A q).1
  have hspan : Jold = Ideal.span (Set.singleton (g K A q)) := by
    calc
      _ = I.map R := hmap.symm
      _ = (Ideal.span (insert q.t.val (Set.singleton q.s.val))).map R := congrArg (Ideal.map R) hp
      _ = Ideal.span (Set.singleton (R q.s.val)) := by
        rw [Ideal.span_insert,Ideal.map_sup,Ideal.map_span,Ideal.map_span]
        simp only [Set.image_singleton,ht,Ideal.span_singleton_zero,bot_sup_eq]
        exact congrArg Ideal.span (Set.image_singleton (f := fun x => R x))
  exact ⟨hspan,affine_generator_regular_of_regular_principal_atlas (Γ₀ K)
    (originalCobleOldStrictTransform_regular_principal_everywhere K) (U₀ K A) (g K A q) hspan⟩

theorem original_coble_actual_GammaA_corrected_old_J_generator (A : D K) :
    (J K).ideal (U₀ K A) = Ideal.span (Set.singleton (u K A)) := by
  let R := ρ K A
  let I := (originalCobleDVRFirstMarkedExceptionalIdeal K (v K)).ideal (U K A)
  have h := original_Coble_first_exceptional_actual_affine_image_in_old K (v K) (U K A)
  exact h.symm.trans
    ((congrArg (Ideal.map R) (originalCobleDVRActualGammaAFrameRadius_generates K A)).trans
      ((Ideal.map_span R _).trans (congrArg Ideal.span (Set.image_singleton (f := ⇑R)))))

theorem original_coble_actual_GammaA_residual_in_same_old_sextic_frame
    (A : D K) (q : Q K A) :
    let h := originalCobleDVRActualGammaAOldImageInPlaneFrame K A
    α K A * originalCobleOldPulledSexticCoefficient K 0 (U₀ K A).val h =
      (u K A)^2 * g K A q ∧ IsUnit (α K A) ∧ IsRegular (u K A) := by
  let C := originalCobleActualGammaAFiniteEulerChart K
  let hU := original_Coble_DVR_unit_cut_le_plane_Xzero K (v K) C.t (A.α*A.y)
  let hOld := originalCobleDVRFirstAffine_fixed_sextic_old_preimage K (v K) 0 (U K A) hU
  let h := originalCobleDVRActualGammaAOldImageInPlaneFrame K A
  have hF : originalCobleDVRActualGammaAOldFixedSextic K A =
      originalCobleOldPulledSexticCoefficient K 0 (U₀ K A).val h := by
    exact (originalCobleDVRPlaneOldSexticAfterExactCut_pullback_identifies_original_F
      K 0 (π₀ K) (U₀ K A).val hOld h).trans
        (congrArg ((π₀ K).appLE (originalCobleCubicSquarePlaneOpen K 0) (U₀ K A).val h)
          (originalCoblePlaneSexticCoefficient_eq_away K 0).symm)
  have hRes := originalCobleDVRActualGammaA_finite_corrected_old_residual K A q
  exact ⟨(congrArg ((α K A) * ·) hF.symm).trans hRes.1,hRes.2⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
