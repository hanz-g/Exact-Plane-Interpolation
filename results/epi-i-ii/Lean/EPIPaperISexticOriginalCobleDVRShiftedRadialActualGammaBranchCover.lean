import EPIPaperISexticOriginalCobleDVRShiftedRadialNativeNumeratorFirstJet
import EPIPaperISexticOriginalCobleOriginalGammaABranchNativeReesMembership
import EPIPaperISexticOriginalCobleDVRShiftedRadialOldChartCut

/-! Each actual old normalized marked branch enters a true selected shifted-radial open
of the first moving family. The selected chart is exactly the old specialization of
the physical numerator sep²·axis, not a chart chosen on a replacement model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] actual_old_Rees_glued_chart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

abbrev originalCobleDVRShiftedGammaNamedBranch (i : Fin 10) (b : Bool) :
    ↥(originalCobleDVRFirstGlued K v) :=
  ((originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K) ≫
      originalCobleDVROldToFirst K v)
    (originalCobleActualABranchPrime K (b,originalCobleFinTenOrder i))

private theorem originalBranchCutJet_exact_normal_trace (i : Fin 10) (b : Bool) (f : Poly₂ K) :
    originalCobleAChartDualEvaluation K (originalOrderedABranchParameter K (b,originalCobleFinTenOrder i))
        (originalOrderedABranchUnit K (b,originalCobleFinTenOrder i))
        (originalCobleAffineNormalizationFromPlane K f) =
      originalCobleEulerDVRPlaneBranchDual K i b f := by
  let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
  let q : Poly₂ K →+* AffineImageRing K := originalCobleAffinePlaneQuotient K
  have h := RingHom.congr_fun (originalCobleEulerDVRPlaneBranchDual_is_actual_jet K i b) f
  change originalCobleAChartDualEvaluation K (originalOrderedABranchParameter K j)
      (originalOrderedABranchUnit K j) (actualImageFactorRing K (q f)) =
    originalCobleEulerDVRPlaneBranchDual K i b f
  refine (originalCobleAChartDualEvaluation_actual_image K _ _ (q f)).trans ?_
  exact h.symm

theorem originalCobleDVRShiftedGammaNamedBranch_some_actual_radial_open
    (i : Fin 10) (b : Bool) :
    ∃ c : K, (c=0 ∨ c=1) ∧
      originalCobleDVRShiftedGammaNamedBranch K v i b ∈ (originalCobleDVRShiftedRadialOpen K v i c).val := by
  obtain ⟨c,hc,hJet⟩ := originalCobleDVR_shifted_native_chart_index_has_branch_firstJet K v i b
  obtain ⟨s,hs,hn,hp⟩ := originalCobleOldCenter_has_literal_twenty_factor_index K
  let j : ActualE0BranchIndex := (b,originalCobleFinTenOrder i)
  let e : Poly₂ K →+* TrivSqZeroExt K K := originalCobleEulerDVRPlaneBranchDual K i b
  let f : Poly₂ K := (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K)))
    (originalCobleDVRShiftedRadialChartIndex K v i c).val
  have h0 : f ≠ 0 := by
    intro h
    apply hJet
    change (e f).snd = 0
    exact congrArg (fun z : TrivSqZeroExt K K => z.snd)
      ((congrArg (fun x : Poly₂ K => e x) h).trans (map_zero e))
  let t := originalCobleDVRShiftedRadialOldChartIndex K v i c h0
  have hRead :
      (originalCobleAChartDualEvaluation K (originalOrderedABranchParameter K j)
        (originalOrderedABranchUnit K j) (originalCobleAffineNormalizationFromPlane K t.val)).snd ≠ 0 := by
    intro h
    exact hJet ((congrArg (fun z : TrivSqZeroExt K K => z.snd)
      (originalBranchCutJet_exact_normal_trace K i b f)).symm.trans h)
  let G := originalCobleGammaConormalAChart K ≫ originalCobleActualStrictTransformInclusion K
  let x := originalCobleActualABranchPrime K j
  let u := originalCobleDVROldToFirst K v
  let U := (originalCobleDVRShiftedRadialOpen K v i c).val
  have hMem : G x ∈ (originalCobleOldReesAffineToGlued K t).opensRange :=
    originalCobleActualGammaA_branch_native_Rees_mem_of_firstJet K s t hs hn hp j hRead
  have hPre : u ⁻¹ᵁ U = (originalCobleOldReesAffineToGlued K t).opensRange :=
    originalCobleDVRShiftedRadialOldChart_preimage K v i c h0
  have hU : u (G x) ∈ U := (Scheme.Hom.mem_preimage u).mp
    ((congrArg (fun V => G x ∈ V) hPre).mpr hMem)
  exact ⟨c,hc,(congrArg (fun w => w ∈ U) (Scheme.Hom.comp_apply G u x)).mpr hU⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
