import EPIPaperISexticOriginalCobleDVRFirstCutDiagram

/-! The exact two Cartesian restrictions of the actual old-to-first
morphism. The global coefficient fibre follows in the separate
existing WholeOldFibre file by the exposed Bool cover. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase TwoOpenRees TwoOpenRelativeCover TwoOpenRelativeGlue
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleDVRPlaneParameterization_isOpenImmersion
attribute [local instance] originalX₀CoverParameterization_openImmersion

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private theorem oldToFirst_overPlane_left :
    (originalCobleOldLeftEmbedding K) ≫ ((originalCobleDVROldToFirst K v) ≫ (originalCobleDVRFirstProjection K v)) = (originalCobleOldLeftEmbedding K) ≫ ((originalCobleGluedOldProjection K) ≫ (originalCobleDVRPlaneCut K)) := by
  have hL := originalCobleDVROldToFirst_left_comm K v
  have hq : (originalCobleDVRMarkedProjCut K v) ≫ (originalCobleDVRLeftProjection K v) = (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))))) := (originalCobleDVRMarkedProjCut_closed_base_cartesian K v).w
  have hφ : (parameterization K) ≫ (originalCobleDVRPlaneCut K) = (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))))) ≫ (originalCobleDVRPlaneParameterization K) := originalCobleDVRPlaneCut_native_X₀_arrow K
  have hold : (originalCobleOldLeftEmbedding K) ≫ (originalCobleGluedOldProjection K) = (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ (parameterization K) := (originalTwoOpen_left_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K) rfl).w.symm
  have hnew : (originalCobleDVRFirstLeft K v) ≫ (originalCobleDVRFirstProjection K v) = (originalCobleDVRLeftProjection K v) ≫ (originalCobleDVRPlaneParameterization K) := (originalCobleDVRFirstLeft_cartesian K v).w.symm
  calc
    _ = ((originalCobleOldLeftEmbedding K) ≫ (originalCobleDVROldToFirst K v)) ≫ (originalCobleDVRFirstProjection K v) := (Category.assoc _ _ _).symm
    _ = ((originalCobleDVRMarkedProjCut K v) ≫ (originalCobleDVRFirstLeft K v)) ≫ (originalCobleDVRFirstProjection K v) := congrArg (fun h => h ≫ (originalCobleDVRFirstProjection K v)) hL
    _ = (originalCobleDVRMarkedProjCut K v) ≫ ((originalCobleDVRFirstLeft K v) ≫ (originalCobleDVRFirstProjection K v)) := Category.assoc _ _ _
    _ = (originalCobleDVRMarkedProjCut K v) ≫ ((originalCobleDVRLeftProjection K v) ≫ (originalCobleDVRPlaneParameterization K)) := congrArg (fun h => (originalCobleDVRMarkedProjCut K v) ≫ h) hnew
    _ = ((originalCobleDVRMarkedProjCut K v) ≫ (originalCobleDVRLeftProjection K v)) ≫ (originalCobleDVRPlaneParameterization K) := (Category.assoc _ _ _).symm
    _ = ((actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K)))))) ≫ (originalCobleDVRPlaneParameterization K) := congrArg (fun h => h ≫ (originalCobleDVRPlaneParameterization K)) hq
    _ = (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ ((Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))))) ≫ (originalCobleDVRPlaneParameterization K)) := Category.assoc _ _ _
    _ = (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ ((parameterization K) ≫ (originalCobleDVRPlaneCut K)) := congrArg (fun h => (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ h) hφ.symm
    _ = ((actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)) ≫ (parameterization K)) ≫ (originalCobleDVRPlaneCut K) := (Category.assoc _ _ _).symm
    _ = ((originalCobleOldLeftEmbedding K) ≫ (originalCobleGluedOldProjection K)) ≫ (originalCobleDVRPlaneCut K) := congrArg (fun h => h ≫ (originalCobleDVRPlaneCut K)) hold.symm
    _ = _ := Category.assoc _ _ _

private theorem oldToFirst_overPlane_right :
    (originalCobleDVROldRightInclusion K) ≫ ((originalCobleDVROldToFirst K v) ≫ (originalCobleDVRFirstProjection K v)) = (originalCobleDVROldRightInclusion K) ≫ ((originalCobleGluedOldProjection K) ≫ (originalCobleDVRPlaneCut K)) := by
  have hR := originalCobleDVROldToFirst_right_comm K v
  have hr : (originalCobleDVRRightArmCut K v) ≫ (Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v)) = (Scheme.Opens.ι (X := (originalPlane K)) (centerComplement (originalCobleOldCenterIdeal K))) ≫ (originalCobleDVRPlaneCut K) := (originalCobleDVRNativeRightCut_plane_cartesian K v).w
  have hold : (originalCobleDVROldRightInclusion K) ≫ (originalCobleGluedOldProjection K) = (Scheme.Opens.ι (X := (originalPlane K)) (centerComplement (originalCobleOldCenterIdeal K))) :=
    (originalTwoOpen_right_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K) rfl).w.symm.trans (Category.id_comp _)
  have hnew : (originalCobleDVRFirstRight K v) ≫ (originalCobleDVRFirstProjection K v) = (Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v)) :=
    (originalCobleDVRFirstRight_cartesian K v).w.symm.trans (Category.id_comp _)
  calc
    _ = ((originalCobleDVROldRightInclusion K) ≫ (originalCobleDVROldToFirst K v)) ≫ (originalCobleDVRFirstProjection K v) := (Category.assoc _ _ _).symm
    _ = ((originalCobleDVRRightArmCut K v) ≫ (originalCobleDVRFirstRight K v)) ≫ (originalCobleDVRFirstProjection K v) := congrArg (fun h => h ≫ (originalCobleDVRFirstProjection K v)) hR
    _ = (originalCobleDVRRightArmCut K v) ≫ ((originalCobleDVRFirstRight K v) ≫ (originalCobleDVRFirstProjection K v)) := Category.assoc _ _ _
    _ = (originalCobleDVRRightArmCut K v) ≫ (Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v)) := congrArg (fun h => (originalCobleDVRRightArmCut K v) ≫ h) hnew
    _ = (Scheme.Opens.ι (X := (originalPlane K)) (centerComplement (originalCobleOldCenterIdeal K))) ≫ (originalCobleDVRPlaneCut K) := hr
    _ = ((originalCobleDVROldRightInclusion K) ≫ (originalCobleGluedOldProjection K)) ≫ (originalCobleDVRPlaneCut K) := congrArg (fun h => h ≫ (originalCobleDVRPlaneCut K)) hold.symm
    _ = _ := Category.assoc _ _ _

theorem originalCobleDVROldToFirst_over_plane : (originalCobleDVROldToFirst K v) ≫ (originalCobleDVRFirstProjection K v) = (originalCobleGluedOldProjection K) ≫ (originalCobleDVRPlaneCut K) := by
  refine (originalCobleDVROldTwoArmOpenCover K).hom_ext _ _ ?_
  intro b
  change Bool at b
  cases b
  · exact oldToFirst_overPlane_left K v
  · exact oldToFirst_overPlane_right K v

private theorem actualCartesian_range {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsOpenImmersion f] [IsOpenImmersion snd] (h : IsPullback fst snd f g) :
    g ⁻¹ᵁ f.opensRange = snd.opensRange := by
  have hset := Scheme.image_preimage_eq_of_isPullback h (Set.univ : Set X)
  apply TopologicalSpace.Opens.ext
  change g.base ⁻¹' Set.range f.base = Set.range snd.base
  simpa only [Set.preimage_univ, Set.image_univ] using hset.symm

theorem originalCobleDVROldToFirst_left_chart :
    IsPullback ((originalCobleDVRMarkedProjCut K v)) ((originalCobleOldLeftEmbedding K)) ((originalCobleDVRFirstLeft K v)) ((originalCobleDVROldToFirst K v)) := by
  let _ : IsOpenImmersion (originalCobleOldLeftEmbedding K) := originalCobleOldLeftEmbedding_isOpenImmersion K
  let _ : IsOpenImmersion (originalCobleDVRFirstLeft K v) :=
    MorphismProperty.of_isPullback (originalCobleDVRFirstLeft_cartesian K v)
      (originalCobleDVRPlaneParameterization_isOpenImmersion K)
  have h₀ : (originalCobleGluedOldProjection K) ⁻¹ᵁ ((parameterization K)).opensRange = ((originalCobleOldLeftEmbedding K)).opensRange :=
    actualCartesian_range (originalTwoOpen_left_cartesian (originalCobleOldRosterA K)
      (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K) rfl)
  have h : (originalCobleDVRFirstProjection K v) ⁻¹ᵁ ((originalCobleDVRPlaneParameterization K)).opensRange = ((originalCobleDVRFirstLeft K v)).opensRange :=
    actualCartesian_range (originalCobleDVRFirstLeft_cartesian K v)
  have hr : ((originalCobleDVRPlaneParameterization K)).opensRange = originalCobleDVRPlane_X₀Open K := by
    apply TopologicalSpace.Opens.ext
    exact originalCobleDVRPlaneParameterization_range K
  have hc : ((originalCobleDVRPlaneCut K)) ⁻¹ᵁ ((originalCobleDVRPlaneParameterization K)).opensRange = ((parameterization K)).opensRange :=
    (congrArg (fun U : ((originalCobleDVRPlane K)).Opens => ((originalCobleDVRPlaneCut K)) ⁻¹ᵁ U) hr).trans
      ((originalCobleDVRPlaneCut_preimage_X₀ K).trans (originalX₀CoverParameterization_range (K := K)).symm)
  have hf : ((originalCobleDVROldToFirst K v)) ⁻¹ᵁ ((originalCobleDVRFirstLeft K v)).opensRange = ((originalCobleOldLeftEmbedding K)).opensRange := calc
    _ = ((originalCobleDVROldToFirst K v)) ⁻¹ᵁ ((originalCobleDVRFirstProjection K v) ⁻¹ᵁ ((originalCobleDVRPlaneParameterization K)).opensRange) :=
      congrArg (fun U : ((originalCobleDVRFirstGlued K v)).Opens => ((originalCobleDVROldToFirst K v)) ⁻¹ᵁ U) h.symm
    _ = ((originalCobleDVROldToFirst K v) ≫ (originalCobleDVRFirstProjection K v)) ⁻¹ᵁ ((originalCobleDVRPlaneParameterization K)).opensRange := (Scheme.Hom.comp_preimage _ _ _).symm
    _ = ((originalCobleGluedOldProjection K) ≫ (originalCobleDVRPlaneCut K)) ⁻¹ᵁ ((originalCobleDVRPlaneParameterization K)).opensRange :=
      congrArg (fun t : (OriginalCobleGluedOldArm K) ⟶ (originalCobleDVRPlane K) => t ⁻¹ᵁ ((originalCobleDVRPlaneParameterization K)).opensRange)
        (originalCobleDVROldToFirst_over_plane K v)
    _ = (originalCobleGluedOldProjection K) ⁻¹ᵁ (((originalCobleDVRPlaneCut K)) ⁻¹ᵁ ((originalCobleDVRPlaneParameterization K)).opensRange) := Scheme.Hom.comp_preimage _ _ _
    _ = (originalCobleGluedOldProjection K) ⁻¹ᵁ ((parameterization K)).opensRange := congrArg (fun U : ((originalPlane K)).Opens => (originalCobleGluedOldProjection K) ⁻¹ᵁ U) hc
    _ = _ := h₀
  exact IsOpenImmersion.isPullback ((originalCobleDVRMarkedProjCut K v)) ((originalCobleOldLeftEmbedding K)) ((originalCobleDVRFirstLeft K v)) ((originalCobleDVROldToFirst K v))
    (originalCobleDVROldToFirst_left_comm K v) hf

theorem originalCobleDVROldToFirst_right_chart :
    IsPullback ((originalCobleDVRRightArmCut K v)) ((originalCobleDVROldRightInclusion K)) ((originalCobleDVRFirstRight K v)) ((originalCobleDVROldToFirst K v)) := by
  let _ : IsOpenImmersion (originalCobleDVROldRightInclusion K) :=
    MorphismProperty.of_isPullback (originalTwoOpen_right_cartesian (originalCobleOldRosterA K) (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K) rfl)
      (inferInstance : IsOpenImmersion (Scheme.Opens.ι (X := (originalPlane K)) (centerComplement (originalCobleOldCenterIdeal K))))
  let _ : IsOpenImmersion (originalCobleDVRFirstRight K v) :=
    MorphismProperty.of_isPullback (originalCobleDVRFirstRight_cartesian K v)
      (inferInstance : IsOpenImmersion (Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v)))
  have h₀ : (originalCobleGluedOldProjection K) ⁻¹ᵁ ((Scheme.Opens.ι (X := (originalPlane K)) (centerComplement (originalCobleOldCenterIdeal K)))).opensRange = ((originalCobleDVROldRightInclusion K)).opensRange :=
    actualCartesian_range (originalTwoOpen_right_cartesian (originalCobleOldRosterA K)
      (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K) rfl)
  have h : (originalCobleDVRFirstProjection K v) ⁻¹ᵁ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v))).opensRange = ((originalCobleDVRFirstRight K v)).opensRange :=
    actualCartesian_range (originalCobleDVRFirstRight_cartesian K v)
  have hc : ((originalCobleDVRPlaneCut K)) ⁻¹ᵁ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v))).opensRange = ((Scheme.Opens.ι (X := (originalPlane K)) (centerComplement (originalCobleOldCenterIdeal K)))).opensRange :=
    (congrArg (fun U : ((originalCobleDVRPlane K)).Opens => ((originalCobleDVRPlaneCut K)) ⁻¹ᵁ U) (Scheme.Opens.opensRange_ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v))).trans
      ((originalCobleDVRPlaneCut_preimage_nativeRight K v).trans
        (Scheme.Opens.opensRange_ι (X := (originalPlane K)) (centerComplement (originalCobleOldCenterIdeal K))).symm)
  have hf : ((originalCobleDVROldToFirst K v)) ⁻¹ᵁ ((originalCobleDVRFirstRight K v)).opensRange = ((originalCobleDVROldRightInclusion K)).opensRange := calc
    _ = ((originalCobleDVROldToFirst K v)) ⁻¹ᵁ ((originalCobleDVRFirstProjection K v) ⁻¹ᵁ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v))).opensRange) :=
      congrArg (fun U : ((originalCobleDVRFirstGlued K v)).Opens => ((originalCobleDVROldToFirst K v)) ⁻¹ᵁ U) h.symm
    _ = ((originalCobleDVROldToFirst K v) ≫ (originalCobleDVRFirstProjection K v)) ⁻¹ᵁ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v))).opensRange := (Scheme.Hom.comp_preimage _ _ _).symm
    _ = ((originalCobleGluedOldProjection K) ≫ (originalCobleDVRPlaneCut K)) ⁻¹ᵁ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v))).opensRange :=
      congrArg (fun t : (OriginalCobleGluedOldArm K) ⟶ (originalCobleDVRPlane K) => t ⁻¹ᵁ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v))).opensRange)
        (originalCobleDVROldToFirst_over_plane K v)
    _ = (originalCobleGluedOldProjection K) ⁻¹ᵁ (((originalCobleDVRPlaneCut K)) ⁻¹ᵁ ((Scheme.Opens.ι (X := (originalCobleDVRPlane K)) (originalCobleDVROffCenter K v))).opensRange) := Scheme.Hom.comp_preimage _ _ _
    _ = (originalCobleGluedOldProjection K) ⁻¹ᵁ ((Scheme.Opens.ι (X := (originalPlane K)) (centerComplement (originalCobleOldCenterIdeal K)))).opensRange := congrArg (fun U : ((originalPlane K)).Opens => (originalCobleGluedOldProjection K) ⁻¹ᵁ U) hc
    _ = _ := h₀
  exact IsOpenImmersion.isPullback ((originalCobleDVRRightArmCut K v)) ((originalCobleDVROldRightInclusion K)) ((originalCobleDVRFirstRight K v)) ((originalCobleDVROldToFirst K v))
    (originalCobleDVROldToFirst_right_comm K v) hf

end EPIPaperISexticProj.E0AlgebraicSpecialization
