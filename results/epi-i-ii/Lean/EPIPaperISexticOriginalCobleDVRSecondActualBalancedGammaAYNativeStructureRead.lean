import EPIPaperISexticOriginalCobleDVRSecondActualConormalAffineRead
import EPIPaperISexticOriginalCobleDVRChosenPhysicalGammaAYBinaryRatio
import EPIPaperISexticOriginalCobleDVRSecondEulerActualRefinementCoefficients

/-! Read the genuine moving y as the actual pullback of X/Z in the
structure ring on the true full original Gamma_A. This is the scalar
that compares the two native conormal rows with O(2) frames. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite Scheme.Modules HomogeneousLocalization BiranII
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Y := originalCobleDVRFirstGlued K (v K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K (v K)
private abbrev I := originalCobleDVRSecondCenter K (v K)
private abbrev E := (originalCobleStrictTransformIsoSource K).hom
private abbrev S := Proj (grade K)
private abbrev W (U : (Y K).affineOpens) := (c K) ⁻¹ᵁ U.val
private abbrev j (U : (Y K).affineOpens) := originalCobleDVRSecondCenterAffineChart K (v K) U
private abbrev D (U : (Y K).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K (v K) U
private abbrev F (U : (Y K).affineOpens) := originalCobleDVRSecondAxisNativeToBinary K (v K) U

theorem original_Coble_DVR_second_actual_conormal_affine_binary_read
    (U : (Y K).affineOpens) (B : (S K).Opens)
    (hB : W K U≤(E K)⁻¹ᵁ B)
    (hB' : ⊤≤(F K U)⁻¹ᵁ B) (a : Γ(S K,B)) :
    originalCobleDVRSecondActualConormalAffineRingRead K (v K) U
      ((E K).appLE B (W K U) hB a) =
      originalCobleDVRSecondAxisNativeRead K (v K) U B hB' a := by
  let w := j K U
  let hW := original_Coble_DVR_second_actual_conormal_affine_chart_top_le K (v K) U
  have h := Scheme.Hom.appLE_comp_appLE w (E K) B (W K U) ⊤ hB hW
  exact congrArg (Scheme.ΓSpecIso (CommRingCat.of (D K U))).hom
    (ConcreteCategory.congr_hom h a)

private abbrev A₀ := OriginalCobleDVRActualGammaAEulerFrameData K
variable (A : A₀ K)
private abbrev U := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev y := originalCobleDVRActualGammaAFrameUnitSection K A A.y
private abbrev Q := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev B := Proj.basicOpen (grade K) (formA K)
omit [CharZero K] [IsAlgClosed K] in
private theorem hZ : B K≤Proj.basicOpen (grade K) (MvPolynomial.X (1 : Fin 2)) := by
  have h : B K=Proj.basicOpen (grade K) (MvPolynomial.X (0 : Fin 2))⊓
      Proj.basicOpen (grade K) (MvPolynomial.X (1 : Fin 2)) :=
    originalCobleGammaBinaryCover_A_overlap K
  exact h.le.trans inf_le_right

theorem original_Coble_DVR_second_actual_GammaA_native_y_structure_read
    (r : Q K A) :
    let hU : W K (U K A)≤(E K)⁻¹ᵁ B K :=
      (originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) (U K A) (B K)).mp
        (original_Coble_DVR_GammaA_native_binary_range K A r)
    (c K).app (U K A).val (y K A) =
      (E K).appLE (B K) (W K (U K A)) hU
        (originalCobleGammaBinaryHomogeneousCoeff K 1 1 (MvPolynomial.X (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X K (0 : Fin 2)) (B K) (hZ K)) := by
  let U₀ := U K A
  let hB := original_Coble_DVR_GammaA_native_binary_range K A r
  let hU := (originalCobleDVRSecondAxisNativeToBinary_range_iff K (v K) U₀ (B K)).mp hB
  let q := Ideal.Quotient.mk ((I K).ideal U₀)
  let g := originalCobleDVRSecondActualConormalAffineRingRead K (v K) U₀
  let a := originalCobleGammaBinaryHomogeneousCoeff K 1 1 (MvPolynomial.X (0 : Fin 2))
    (MvPolynomial.isHomogeneous_X K (0 : Fin 2)) (B K) (hZ K)
  let x := (y K A)
  have hres : originalCobleDVRSecondAffineRestriction K (v K) (le_rfl : U₀≤U₀) x=x := by
    change (Y K).presheaf.map (homOfLE (show U₀.val≤U₀.val from le_rfl)).op x=x
    have h : homOfLE (show U₀.val≤U₀.val from le_rfl)=𝟙 U₀.val := Subsingleton.elim _ _
    rw [h,op_id]
    exact ConcreteCategory.congr_hom ((Y K).presheaf.map_id (op U₀.val)) x
  have hq : q x=originalCobleDVRSecondAxisNativeRead K (v K) U₀ (B K) hB a :=
    (congrArg q hres.symm).trans
      ((original_Coble_chosen_physical_GammaA_y_is_actual_binary_XZ K A U₀ le_rfl (B K) hB (hZ K)).trans
        (originalCobleDVRSecondAxisNativePolyRead_X_is_literal_coefficient K (v K) U₀ (B K) hB 1 (hZ K)))
  apply original_Coble_DVR_second_actual_conormal_affine_read_injective K (v K) U₀
  exact (original_Coble_DVR_second_actual_conormal_affine_read_quotient K (v K) U₀ x).trans
    (hq.trans (original_Coble_DVR_second_actual_conormal_affine_binary_read K U₀ (B K) hU hB a).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
