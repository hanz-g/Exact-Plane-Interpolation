import EPIPaperISexticOriginalCobleDVRActualEulerBranchCellComparison
import EPIPaperISexticOriginalCobleDVRSecondActualEulerSeamCanonicalGenerators
import EPIPaperISexticOriginalCobleDVRSecondActualEveryNativeRowAffineRead

/-! The true chosen finite Euler branch has EXACTLY equal native
structural coefficient reads of the actual row old generator τ/Q.s
and the actual canonical seam polynomial z−y². No abstract frame,
unit choice, overlap y-read or arbitrary λ=1 assumption. -/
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
local instance nativeRowOpen : IsOpenImmersion (b K) :=
  @IsOpenImmersion.comp _ _ _
    (ambientNativeChartArrow (J K) (Q K).s) (originalCobleDVRSecondGlobalReesChart K (v K) (U K))
    (nativeAmbientChart_isOpenImmersion (J K) (Q K).s)
    (originalCobleDVRSecondGlobalReesChart_isOpenImmersion K (v K) (U K))
private theorem hb : (⊤ : (Spec (B K)).Opens)≤(b K)⁻¹ᵁ V K :=
  (b K).preimage_opensRange.ge
private theorem hC : (c K).opensRange=O K := original_actual_Euler_seam_cell_range K 1 0
private theorem hc : (⊤ : (Spec (C K)).Opens)≤(c K)⁻¹ᵁ O K := by
  rw [← hC K]
  exact (c K).preimage_opensRange.ge

theorem original_Coble_W_chosen_finite_branch_structural_coefficients_match
    (e : D K ≃+* SrcA K) (i : ActualE0BranchIndex) :
    k K e i ((Scheme.ΓSpecIso (B K)).hom ((b K).appLE (V K) ⊤ (hb K) (a K))) =
      q K i ((Scheme.ΓSpecIso (C K)).hom ((c K).appLE (O K) ⊤ (hc K) (g K))) := by
  let E := originalCobleDVRSecondActualEveryNativeRowRead K (v K) (U K) (Q K).s
  have ha : (Scheme.ΓSpecIso (B K)).hom ((b K).appLE (V K) ⊤ (hb K) (a K)) =
      reesChartRatio (J K) (Q K).s (Q K).t :=
    E.apply_symm_apply _
  let E' := actualAffineOpenSpecRead (c K) (O K) (hC K) (hc K)
  have hg : (Scheme.ΓSpecIso (C K)).hom ((c K).appLE (O K) ⊤ (hc K) (g K)) =
      originalCobleDVRSecondActualEulerSeamPolynomial K 1 0 :=
    E'.apply_symm_apply _
  have hP : originalCobleDVRSecondActualEulerSeamPolynomial K 1 0 =
      (Polynomial.X : (K[X])[X])-(Polynomial.C (Polynomial.X : K[X]))^2 := by
    simp [originalCobleDVRSecondActualEulerSeamPolynomial,map_pow]
  exact (congrArg (k K e i) ha).trans
    ((originalCobleDVRActualEulerBranchNativeRingMap_slope K (A K) (Q K) e i).trans
      ((congrArg (q K i) hP).symm.trans (congrArg (q K i) hg.symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
