import EPIPaperISexticOriginalCobleDVRSecondActualEulerLaurentCellRanges
import EPIPaperISexticOriginalCobleDVRSecondActualEulerFramedPolynomialCells
import EPIActualBinaryProjectedSignedRatioCoordinates
import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap

/-! Actual canonical finite Euler rectangle and its two genuine
Laurent overlaps. The native affine ring, horizontal/vertical
maps and ordered units are all forced by the actual arrows. -/
noncomputable section
namespace EPI.ActualOpenRangeIso
open AlgebraicGeometry CategoryTheory Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem affine_open_factor_square {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    {U V : X.Opens} (h : U ≤ V)
    (e : U.toScheme ≅ Spec (CommRingCat.of S)) (f : V.toScheme ≅ Spec (CommRingCat.of R))
    (r : R →+* S) (hr : e.inv ≫ U.ι = Spec.map (CommRingCat.ofHom r) ≫ (f.inv ≫ V.ι)) :
    e.inv ≫ X.homOfLE h = Spec.map (CommRingCat.ofHom r) ≫ f.inv := by
  apply (cancel_mono V.ι).mp
  exact ((Category.assoc e.inv (X.homOfLE h) V.ι).trans
    (congrArg (e.inv ≫ ·) (X.homOfLE_ι h))).trans
      (hr.trans (Category.assoc _ _ _).symm)

end EPI.ActualOpenRangeIso

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory Scheme.Modules LaurentPolynomial
open EPI.ActualOpenRangeIso EPI.ActualAffineChartGlobalCoordinates
open EPI.ActualBinaryPolynomialChartRatioCoordinates EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev y := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev W₀ := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
abbrev originalActualEulerP00 : Cell.{u} := (⟨1⟩,⟨0⟩)
abbrev originalActualEulerPYInfinity : Cell.{u} := (⟨0⟩,⟨0⟩)
abbrev originalActualEulerPZInfinity : Cell.{u} := (⟨1⟩,⟨1⟩)
private abbrev C₀ (p : Cell.{u}) := C K (v K) (z K) p
abbrev originalActualEulerHOpen : (W₀ K).Opens :=
  C₀ K originalActualEulerP00 ⊓ C₀ K originalActualEulerPYInfinity
abbrev originalActualEulerVOpen : (W₀ K).Opens :=
  C₀ K originalActualEulerP00 ⊓ C₀ K originalActualEulerPZInfinity
private abbrev H := originalActualEulerHOpen K
private abbrev V := originalActualEulerVOpen K
private abbrev hArrow := originalCobleDVRSecondActualEulerHorizontalLaurentArrow K 1 0
private abbrev vArrow := originalCobleDVRSecondActualEulerVerticalLaurentArrow K 1 0
private abbrev j (p : Cell.{u}) := originalCobleDVRSecondActualEulerPolynomialCell K p.1.down p.2.down
private abbrev HL := standardBinaryProductHorizontalLaurentMap K false
private abbrev HR := standardBinaryProductHorizontalLaurentMap K true
private abbrev VL := standardBinaryProductVerticalLaurentMap K false
private abbrev VR := standardBinaryProductVerticalLaurentMap K true
private abbrev D (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K)

private theorem hRange : (hArrow K).opensRange = H K :=
  (originalCobleDVRSecondActualEulerHorizontalLaurentArrow_range K 1 0).trans
    (congrArg₂ (· ⊓ ·) (originalCobleDVRSecondActualEulerPolynomialCell_range K 1 0)
      (originalCobleDVRSecondActualEulerPolynomialCell_range K 0 0))
private theorem vRange : (vArrow K).opensRange = V K :=
  (originalCobleDVRSecondActualEulerVerticalLaurentArrow_range K 1 0).trans
    (congrArg₂ (· ⊓ ·) (originalCobleDVRSecondActualEulerPolynomialCell_range K 1 0)
      (originalCobleDVRSecondActualEulerPolynomialCell_range K 1 1))
def originalActualEulerHChart : (H K).toScheme ≅ Spec (CommRingCat.of ((LaurentPolynomial K)[X])) :=
  isoOfOpenRangeEq (hArrow K) (H K) (hRange K)
def originalActualEulerVChart : (V K).toScheme ≅ Spec (CommRingCat.of (LaurentPolynomial (K[X]))) :=
  isoOfOpenRangeEq (vArrow K) (V K) (vRange K)
theorem original_actual_Euler_HChart_over_W :
    (originalActualEulerHChart K).inv ≫ (H K).ι = hArrow K :=
  isoOfOpenRangeEq_over (hArrow K) (H K) (hRange K)
theorem original_actual_Euler_VChart_over_W :
    (originalActualEulerVChart K).inv ≫ (V K).ι = vArrow K :=
  isoOfOpenRangeEq_over (vArrow K) (V K) (vRange K)

private abbrev P (d t : ℕ) (b : TargetFrames K (v K) (z K) d) (p : Cell.{u}) :=
  originalCobleDVRSecondActualEulerFramedPolynomialCell K d t b p

theorem original_actual_Euler_HChart_left (d t : ℕ)
    (b : TargetFrames K (v K) (z K) d) :
    (originalActualEulerHChart K).inv ≫ (W₀ K).homOfLE
      (show H K ≤ (P K d t b originalActualEulerP00).U from inf_le_left) =
      Spec.map (CommRingCat.ofHom (HL K)) ≫ (P K d t b originalActualEulerP00).affine.inv :=
  affine_open_factor_square inf_le_left (originalActualEulerHChart K)
    (P K d t b originalActualEulerP00).affine (HL K)
    ((original_actual_Euler_HChart_over_W K).trans
      (congrArg (Spec.map (CommRingCat.ofHom (HL K)) ≫ ·)
        (original_Coble_actual_Euler_framed_cell_arrow K d t b originalActualEulerP00).symm))

theorem original_actual_Euler_HChart_right (d t : ℕ)
    (b : TargetFrames K (v K) (z K) d) :
    (originalActualEulerHChart K).inv ≫ (W₀ K).homOfLE
      (show H K ≤ (P K d t b originalActualEulerPYInfinity).U from inf_le_right) =
      Spec.map (CommRingCat.ofHom (HR K)) ≫ (P K d t b originalActualEulerPYInfinity).affine.inv :=
  affine_open_factor_square inf_le_right (originalActualEulerHChart K)
    (P K d t b originalActualEulerPYInfinity).affine (HR K)
    ((original_actual_Euler_HChart_over_W K).trans
      ((originalCobleDVRSecondActualEulerHorizontalLaurentArrow_right K 1 0).trans
        (congrArg (Spec.map (CommRingCat.ofHom (HR K)) ≫ ·)
          (original_Coble_actual_Euler_framed_cell_arrow K d t b originalActualEulerPYInfinity).symm)))

theorem original_actual_Euler_VChart_left (d t : ℕ)
    (b : TargetFrames K (v K) (z K) d) :
    (originalActualEulerVChart K).inv ≫ (W₀ K).homOfLE
      (show V K ≤ (P K d t b originalActualEulerP00).U from inf_le_left) =
      Spec.map (CommRingCat.ofHom (VL K)) ≫ (P K d t b originalActualEulerP00).affine.inv :=
  affine_open_factor_square inf_le_left (originalActualEulerVChart K)
    (P K d t b originalActualEulerP00).affine (VL K)
    ((original_actual_Euler_VChart_over_W K).trans
      (congrArg (Spec.map (CommRingCat.ofHom (VL K)) ≫ ·)
        (original_Coble_actual_Euler_framed_cell_arrow K d t b originalActualEulerP00).symm))

theorem original_actual_Euler_VChart_right (d t : ℕ)
    (b : TargetFrames K (v K) (z K) d) :
    (originalActualEulerVChart K).inv ≫ (W₀ K).homOfLE
      (show V K ≤ (P K d t b originalActualEulerPZInfinity).U from inf_le_right) =
      Spec.map (CommRingCat.ofHom (VR K)) ≫ (P K d t b originalActualEulerPZInfinity).affine.inv :=
  affine_open_factor_square inf_le_right (originalActualEulerVChart K)
    (P K d t b originalActualEulerPZInfinity).affine (VR K)
    ((original_actual_Euler_VChart_over_W K).trans
      ((originalCobleDVRSecondActualEulerVerticalLaurentArrow_right K 1 0).trans
        (congrArg (Spec.map (CommRingCat.ofHom (VR K)) ≫ ·)
          (original_Coble_actual_Euler_framed_cell_arrow K d t b originalActualEulerPZInfinity).symm)))

private theorem hH : H K ≤ (y K) ⁻¹ᵁ (D K 1 ⊓ D K 0) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
private theorem hV : V K ≤ (z K) ⁻¹ᵁ (D K 0 ⊓ D K 1) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)

abbrev originalActualEulerYUnit : (Γ((H K).toScheme,⊤))ˣ :=
  originalCobleWNamedBidegreeModelHorizontalUnit K (v K) (z K) 1 0 0
abbrev originalActualEulerZUnit : (Γ((V K).toScheme,⊤))ˣ :=
  originalCobleWNamedBidegreeModelVerticalUnit K (v K) (z K) 1 0 1

theorem original_actual_Euler_HChart_ratio :
    affineChartGlobalCoordinates (originalActualEulerHChart K)
      (↑(originalActualEulerYUnit K) : Γ((H K).toScheme,⊤)) = Polynomial.C (T (1 : ℤ)) := by
  let r : K[X] →+* (LaurentPolynomial K)[X] := Polynomial.C.comp Polynomial.toLaurent
  have hr : (originalActualEulerHChart K).inv ≫ ((H K).ι ≫ y K) =
      Spec.map (CommRingCat.ofHom r) ≫ standardBinaryPolynomialChartArrow K 1 := by
    rw [← Category.assoc,original_actual_Euler_HChart_over_W]
    change (Spec.map (CommRingCat.ofHom (HL K)) ≫ j K originalActualEulerP00) ≫ y K = _
    rw [Category.assoc,originalCobleDVRSecondActualEulerPolynomialCell_y,← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp,standardBinaryProductHorizontalLaurentMap_y]
  exact (actual_binary_projected_signed_ratio_coordinate K (y K) 1 (H K) (hH K)
    (originalActualEulerHChart K) r hr).trans
      (congrArg Polynomial.C (Polynomial.toLaurent_X (R := K)))

theorem original_actual_Euler_VChart_ratio :
    affineChartGlobalCoordinates (originalActualEulerVChart K)
      (↑(originalActualEulerZUnit K) : Γ((V K).toScheme,⊤)) = T (1 : ℤ) := by
  let r := (standardBinaryProductLaurentCoefficientMap K).comp
    (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K)
  have hr : (originalActualEulerVChart K).inv ≫ ((V K).ι ≫ z K) =
      Spec.map (CommRingCat.ofHom r) ≫ standardBinaryPolynomialChartArrow K 0 := by
    rw [← Category.assoc,original_actual_Euler_VChart_over_W]
    change (Spec.map (CommRingCat.ofHom (VL K)) ≫ j K originalActualEulerP00) ≫ z K = _
    rw [Category.assoc,originalCobleDVRSecondActualEulerPolynomialCell_z,← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp,standardBinaryProductVerticalLaurentMap_z]
  exact (actual_binary_projected_signed_ratio_coordinate K (z K) 0 (V K) (hV K)
    (originalActualEulerVChart K) r hr).trans
      ((congrArg (standardBinaryProductLaurentCoefficientMap K) (Polynomial.toLaurent_X (R := K))).trans
        (standardBinaryProductLaurentCoefficientMap_T K 1))

end EPIPaperISexticProj.E0AlgebraicSpecialization
