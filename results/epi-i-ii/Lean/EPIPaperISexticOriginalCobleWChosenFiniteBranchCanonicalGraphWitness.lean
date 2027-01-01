import EPIPaperISexticOriginalCobleWChosenFiniteBranchStructuralCoefficientMatch
import EPIPaperISexticOriginalCobleWChosenFiniteBranchStructuralOpenData
import EPIActualSpecCommonOpenStructuralGraph

/-! ACTUAL chosen finite branch graph hEq, on the very same original
affine physical row and canonical cell. The original Γ_A coefficient
iso is chosen from its proved true existence; the branch comparison
is the actual z−y² in the actual localized polynomial ring. No
unsquared overlap Y premise, unit scale or abstract graph model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart EPI.ActualAffineOpenSpecRingRead
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A := originalCobleDVRActualEulerChosenFrame K
private abbrev Q := originalCobleDVRActualEulerChosenFiniteOrdered K
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K (A K)
private abbrev J := (originalCobleDVRSecondCenter K (v K)).ideal (U K)
private abbrev D := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K)
private abbrev B := CommRingCat.of (actualReesChart (J K) (Q K).s)
private abbrev C := CommRingCat.of ((K[X])[X])
private abbrev L (i : ActualE0BranchIndex) := CommRingCat.of (originalCobleActualEulerBranchLocalRing K i)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev b := originalCobleDVRSecondGlobalDegreeOneArrow K (v K) (U K) (Q K).s
private abbrev c := originalCobleDVRSecondActualEulerPolynomialCell K 1 0
private abbrev V := (originalCobleDVRSecondActualEveryNativeRowAffine K (v K) (U K) (Q K).s).val
private abbrev O := originalActualEulerSeamCellOpen K 1 0
private abbrev a := originalCobleDVRSecondActualEveryNativeRowOldGenerator K (v K) (U K) (Q K).s (Q K).t
private abbrev g := originalActualEulerSeamCanonicalGenerator K 1 0
private abbrev k (e : D K ≃+* SrcA K) (i : ActualE0BranchIndex) : B K ⟶ L K i :=
  CommRingCat.ofHom ((originalCobleDVRActualEulerBranchNativeRingMap K (A K) (Q K) e i).comp
    (nativeExceptionalChartQuotient (J K) (Q K).s))
private abbrev q (i : ActualE0BranchIndex) : C K ⟶ L K i := CommRingCat.ofHom (algebraMap _ _)
local instance chosenFiniteGraphWitnessnativeRowOpen : IsOpenImmersion (b K) :=
  @IsOpenImmersion.comp _ _ _
    (ambientNativeChartArrow (J K) (Q K).s) (originalCobleDVRSecondGlobalReesChart K (v K) (U K))
    (nativeAmbientChart_isOpenImmersion (J K) (Q K).s)
    (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K (v K) (U K))
private abbrev f := originalCobleDVRSecondGlobalWToSecond K (v K)
private abbrev s (i : ActualE0BranchIndex) := Spec.map (q K i)≫c K
local instance chosenFiniteGraphWitnessbranchLocalizationOpen (i : ActualE0BranchIndex) : IsOpenImmersion (Spec.map (q K i)) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap ((K[X])[X]) (Localization.Away (originalCobleActualEulerBranchDenominator K i)))))
  infer_instance
local instance chosenFiniteGraphWitnessbranchImageOpen (i : ActualE0BranchIndex) : IsOpenImmersion (s K i) :=
  @IsOpenImmersion.comp _ _ _ (Spec.map (q K i)) (c K) inferInstance inferInstance
private theorem hb : (⊤ : (Spec (B K)).Opens)≤(b K)⁻¹ᵁ V K :=
  (b K).preimage_opensRange.ge
private theorem hC : (c K).opensRange=O K := original_actual_Euler_seam_cell_range K 1 0
private theorem hc : (⊤ : (Spec (C K)).Opens)≤(c K)⁻¹ᵁ O K := by
  rw [← hC K]
  exact (c K).preimage_opensRange.ge

theorem original_Coble_W_chosen_finite_branch_canonical_graph_witness
    (i : ActualE0BranchIndex) :
    ∃ hA : (s K i).opensRange≤(f K)⁻¹ᵁ V K,
    ∃ hD : (s K i).opensRange≤O K,
      ((s K i).opensRange : Set (W K)).Nonempty ∧
      (W K).presheaf.map (homOfLE hA).op ((f K).app (V K) (a K)) =
        (W K).presheaf.map (homOfLE hD).op (g K) := by
  obtain ⟨e,_,he⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K (A K)
  obtain ⟨_,hA,hD,hN,hTri⟩ := original_Coble_W_chosen_finite_branch_structural_open_data K e i he
  have hMatch := original_Coble_W_chosen_finite_branch_structural_coefficients_match K e i
  exact ⟨hA,hD,hN,
    actual_Spec_common_open_structural_graph (f K) (s K i) (V K) (O K) hA hD
      (b K) (c K) (k K e i) (q K i) (hb K) (hc K) hTri rfl (a K) (g K) hMatch⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
