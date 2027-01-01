import EPIPaperISexticOriginalCobleDVRSecondActualEulerLaurentFrameGeometry

/-! All actual Euler horizontal/vertical model-unit coordinates,
including the opposite two edges needed for the standalone W
normal line. No extending target frame, d or t is used. The
finite H/V rank endpoint is already verified; we use the very
same geometric Laurent maps and general projected ratio theorem. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory Scheme.Modules LaurentPolynomial
open EPI.ActualOpenRangeIso EPI.ActualAffineChartGlobalCoordinates
open EPI.ActualBinaryPolynomialChartRatioCoordinates
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev y := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
abbrev originalActualEulerSeamCellOpen (i j : Fin 2) :=
  originalCobleDVRSecondWActualEulerCell K (v K) (z K) i j
private abbrev C (i j : Fin 2) := originalActualEulerSeamCellOpen K i j
abbrev originalActualEulerSeamHOpen (i j : Fin 2) : (W₀ K).Opens :=
  C K i j ⊓ C K i.rev j
abbrev originalActualEulerSeamVOpen (i j : Fin 2) : (W₀ K).Opens :=
  C K i j ⊓ C K i j.rev
private abbrev H (i j : Fin 2) := originalActualEulerSeamHOpen K i j
private abbrev V (i j : Fin 2) := originalActualEulerSeamVOpen K i j
private abbrev hArrow (i j : Fin 2) := originalCobleDVRSecondActualEulerHorizontalLaurentArrow K i j
private abbrev vArrow (i j : Fin 2) := originalCobleDVRSecondActualEulerVerticalLaurentArrow K i j
private abbrev cellArrow (i k : Fin 2) := originalCobleDVRSecondActualEulerPolynomialCell K i k
private abbrev HL := standardBinaryProductHorizontalLaurentMap K false
private abbrev HR := standardBinaryProductHorizontalLaurentMap K true
private abbrev VL := standardBinaryProductVerticalLaurentMap K false
private abbrev VR := standardBinaryProductVerticalLaurentMap K true
private abbrev D (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)

theorem original_actual_Euler_seam_cell_range (i j : Fin 2) :
    (originalCobleDVRSecondActualEulerPolynomialCell K i j).opensRange=C K i j :=
  originalCobleDVRSecondActualEulerPolynomialCell_range K i j
private theorem hRange (i j : Fin 2) : (hArrow K i j).opensRange = H K i j :=
  (originalCobleDVRSecondActualEulerHorizontalLaurentArrow_range K i j).trans
    (congrArg₂ (· ⊓ ·) (original_actual_Euler_seam_cell_range K i j)
      (original_actual_Euler_seam_cell_range K i.rev j))
private theorem vRange (i j : Fin 2) : (vArrow K i j).opensRange = V K i j :=
  (originalCobleDVRSecondActualEulerVerticalLaurentArrow_range K i j).trans
    (congrArg₂ (· ⊓ ·) (original_actual_Euler_seam_cell_range K i j)
      (original_actual_Euler_seam_cell_range K i j.rev))
def originalActualEulerSeamCellChart (i j : Fin 2) :
    (C K i j).toScheme ≅ Spec (CommRingCat.of ((K[X])[X])) :=
  isoOfOpenRangeEq (cellArrow K i j) (C K i j) (original_actual_Euler_seam_cell_range K i j)
def originalActualEulerSeamHChart (i j : Fin 2) :
    (H K i j).toScheme ≅ Spec (CommRingCat.of ((LaurentPolynomial K)[X])) :=
  isoOfOpenRangeEq (hArrow K i j) (H K i j) (hRange K i j)
def originalActualEulerSeamVChart (i j : Fin 2) :
    (V K i j).toScheme ≅ Spec (CommRingCat.of (LaurentPolynomial (K[X]))) :=
  isoOfOpenRangeEq (vArrow K i j) (V K i j) (vRange K i j)
theorem original_actual_Euler_seam_CellChart_over_W (i j : Fin 2) :
    (originalActualEulerSeamCellChart K i j).inv≫(C K i j).ι=cellArrow K i j :=
  isoOfOpenRangeEq_over (cellArrow K i j) (C K i j) (original_actual_Euler_seam_cell_range K i j)
theorem original_actual_Euler_seam_HChart_over_W (i j : Fin 2) :
    (originalActualEulerSeamHChart K i j).inv≫(H K i j).ι=hArrow K i j :=
  isoOfOpenRangeEq_over (hArrow K i j) (H K i j) (hRange K i j)
theorem original_actual_Euler_seam_VChart_over_W (i j : Fin 2) :
    (originalActualEulerSeamVChart K i j).inv≫(V K i j).ι=vArrow K i j :=
  isoOfOpenRangeEq_over (vArrow K i j) (V K i j) (vRange K i j)
private theorem hH (i j : Fin 2) : H K i j ≤ (y K) ⁻¹ᵁ (D K i ⊓ D K i.rev) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
private theorem hV (i j : Fin 2) : V K i j ≤ (z K) ⁻¹ᵁ (D K j ⊓ D K j.rev) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
abbrev originalActualEulerSeamYUnit (i j : Fin 2) : (Γ((H K i j).toScheme,⊤))ˣ :=
  originalCobleWNamedBidegreeModelHorizontalUnit K (v K) (z K) i i.rev j
abbrev originalActualEulerSeamZUnit (i j : Fin 2) : (Γ((V K i j).toScheme,⊤))ˣ :=
  originalCobleWNamedBidegreeModelVerticalUnit K (v K) (z K) i j j.rev

theorem original_actual_Euler_seam_HChart_ratio (i k : Fin 2) :
    affineChartGlobalCoordinates (originalActualEulerSeamHChart K i k)
      (↑(originalActualEulerSeamYUnit K i k) : Γ((H K i k).toScheme,⊤)) = Polynomial.C (T (1 : ℤ)) := by
  let r : K[X] →+* (LaurentPolynomial K)[X] := Polynomial.C.comp Polynomial.toLaurent
  have hr : (originalActualEulerSeamHChart K i k).inv ≫ ((H K i k).ι ≫ y K) =
      Spec.map (CommRingCat.ofHom r) ≫ standardBinaryPolynomialChartArrow K i := by
    rw [← Category.assoc,original_actual_Euler_seam_HChart_over_W]
    change (Spec.map (CommRingCat.ofHom (HL K)) ≫ cellArrow K i k) ≫ y K = _
    rw [Category.assoc,originalCobleDVRSecondActualEulerPolynomialCell_y,← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp,standardBinaryProductHorizontalLaurentMap_y]
  exact (actual_binary_projected_signed_ratio_coordinate K (y K) i (H K i k) (hH K i k)
    (originalActualEulerSeamHChart K i k) r hr).trans
      (congrArg Polynomial.C (Polynomial.toLaurent_X (R := K)))

theorem original_actual_Euler_seam_VChart_ratio (i k : Fin 2) :
    affineChartGlobalCoordinates (originalActualEulerSeamVChart K i k)
      (↑(originalActualEulerSeamZUnit K i k) : Γ((V K i k).toScheme,⊤)) = T (1 : ℤ) := by
  let r := (standardBinaryProductLaurentCoefficientMap K).comp
    (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K)
  have hr : (originalActualEulerSeamVChart K i k).inv ≫ ((V K i k).ι ≫ z K) =
      Spec.map (CommRingCat.ofHom r) ≫ standardBinaryPolynomialChartArrow K k := by
    rw [← Category.assoc,original_actual_Euler_seam_VChart_over_W]
    change (Spec.map (CommRingCat.ofHom (VL K)) ≫ cellArrow K i k) ≫ z K = _
    rw [Category.assoc,originalCobleDVRSecondActualEulerPolynomialCell_z,← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp,standardBinaryProductVerticalLaurentMap_z]
  exact (actual_binary_projected_signed_ratio_coordinate K (z K) k (V K i k) (hV K i k)
    (originalActualEulerSeamVChart K i k) r hr).trans
      ((congrArg (standardBinaryProductLaurentCoefficientMap K) (Polynomial.toLaurent_X (R := K))).trans
        (standardBinaryProductLaurentCoefficientMap_T K 1))

theorem original_actual_Euler_seam_HChart_left (i k : Fin 2) :
    (originalActualEulerSeamHChart K i k).inv≫(W₀ K).homOfLE
      (show H K i k ≤ C K i k from inf_le_left) =
      Spec.map (CommRingCat.ofHom (HL K))≫(originalActualEulerSeamCellChart K i k).inv :=
  affine_open_factor_square inf_le_left (originalActualEulerSeamHChart K i k)
    (originalActualEulerSeamCellChart K i k) (HL K)
    ((original_actual_Euler_seam_HChart_over_W K i k).trans
      (congrArg (Spec.map (CommRingCat.ofHom (HL K)) ≫ ·)
        (original_actual_Euler_seam_CellChart_over_W K i k).symm))

theorem original_actual_Euler_seam_HChart_right (i k : Fin 2) :
    (originalActualEulerSeamHChart K i k).inv≫(W₀ K).homOfLE
      (show H K i k ≤ C K i.rev k from inf_le_right) =
      Spec.map (CommRingCat.ofHom (HR K))≫(originalActualEulerSeamCellChart K i.rev k).inv :=
  affine_open_factor_square inf_le_right (originalActualEulerSeamHChart K i k)
    (originalActualEulerSeamCellChart K i.rev k) (HR K)
    ((original_actual_Euler_seam_HChart_over_W K i k).trans
      ((originalCobleDVRSecondActualEulerHorizontalLaurentArrow_right K i k).trans
        (congrArg (Spec.map (CommRingCat.ofHom (HR K)) ≫ ·)
          (original_actual_Euler_seam_CellChart_over_W K i.rev k).symm)))

theorem original_actual_Euler_seam_VChart_left (i k : Fin 2) :
    (originalActualEulerSeamVChart K i k).inv≫(W₀ K).homOfLE
      (show V K i k ≤ C K i k from inf_le_left) =
      Spec.map (CommRingCat.ofHom (VL K))≫(originalActualEulerSeamCellChart K i k).inv :=
  affine_open_factor_square inf_le_left (originalActualEulerSeamVChart K i k)
    (originalActualEulerSeamCellChart K i k) (VL K)
    ((original_actual_Euler_seam_VChart_over_W K i k).trans
      (congrArg (Spec.map (CommRingCat.ofHom (VL K)) ≫ ·)
        (original_actual_Euler_seam_CellChart_over_W K i k).symm))

theorem original_actual_Euler_seam_VChart_right (i k : Fin 2) :
    (originalActualEulerSeamVChart K i k).inv≫(W₀ K).homOfLE
      (show V K i k ≤ C K i k.rev from inf_le_right) =
      Spec.map (CommRingCat.ofHom (VR K))≫(originalActualEulerSeamCellChart K i k.rev).inv :=
  affine_open_factor_square inf_le_right (originalActualEulerSeamVChart K i k)
    (originalActualEulerSeamCellChart K i k.rev) (VR K)
    ((original_actual_Euler_seam_VChart_over_W K i k).trans
      ((originalCobleDVRSecondActualEulerVerticalLaurentArrow_right K i k).trans
        (congrArg (Spec.map (CommRingCat.ofHom (VR K)) ≫ ·)
          (original_actual_Euler_seam_CellChart_over_W K i k.rev).symm)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
