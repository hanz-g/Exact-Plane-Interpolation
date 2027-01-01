import EPIActualNativeAffineClosedConormalSquareTopRead
import EPIPaperISexticOriginalCobleDVRSecondActualLocalConormalTilde
import EPIPaperISexticOriginalCobleDVRSecondActualOldConormalGeneratorBasis

/-! Thin original literal binding to the exact actual affine closed square native read. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualNativeAffineClosedConormalSquareTopRead
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
variable (r : OriginalCobleDVRSecondCentralPairIndex K v)
private abbrev R := Γ(F K v,r.U.val)
private abbrev J := (I K v).ideal r.U
private abbrev Q := CommRingCat.of ((R K v r) ⧸ J K v r)
private abbrev u := r.U.property.fromSpec
private abbrev b := originalCobleDVRSecondCenterAffineChart K v r.U
private abbrev q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J K v r)))
private abbrev W := (c K v) ⁻¹ᵁ r.U.val
private abbrev M := (I K v).sheaf
private abbrev N := (Scheme.Modules.pullback (c K v)).obj (M K v)
private abbrev S (x : J K v r) := originalCobleDVRSecondActualConormalPairSection K v r x

theorem original_Coble_DVR_second_actual_conormal_chart_top_le :
    (⊤ : (Spec (Q K v r)).Opens)≤(b K v r) ⁻¹ᵁ W K v r := by
  let _ : IsOpenImmersion (b K v r) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v r.U
  have hRange : (b K v r).opensRange=W K v r :=
    TopologicalSpace.Opens.ext (originalCobleDVRSecondCenterAffineChart_range K v r.U)
  rw [← hRange,Scheme.Hom.preimage_opensRange]

/-- Both genuine pullbacks and all section inclusions are retained in
this exact chart computation. -/
theorem original_Coble_DVR_second_actual_local_conormal_section_read (x : J K v r) :
    (originalCobleDVRSecondActualLocalConormalTildeIso K v r.U).hom.app ⊤
      (actualNativePullSectionLE (b K v r) (N K v) (W K v r) ⊤ (original_Coble_DVR_second_actual_conormal_chart_top_le K v r)
        (actualNativePullSection (c K v) (M K v) r.U.val (S K v r x))) =
      tilde.toOpen (ModuleCat.of (Q K v r) (J K v r).Cotangent) ⊤ ((J K v r).toCotangent x) := by
  exact actual_native_affine_closed_conormal_square_top_read r.U (I K v)
    (c K v) (b K v r) (originalCobleDVRSecondCenterAffineChart_over_first K v r.U)
    (original_Coble_DVR_second_actual_affine_centre_top_map K v r.U)
    (original_Coble_DVR_second_actual_conormal_chart_top_le K v r) x

end EPIPaperISexticProj.E0AlgebraicSpecialization
