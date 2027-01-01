import EPIPaperISexticOriginalCobleWActualVerticalNativePhysicalFrames
import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameRestriction
import EPIPaperISexticOriginalCobleWNativePhysicalCellFrameFromFirst
import EPIPaperISexticOriginalCobleDVRSecondNativeOverlapIsPhysicalIntersection

/-! On one genuine same-affine pair, the actual native chosen physical
frames give the literal target edge scalar. This is the reference
Gamma_A witness in the integral-W vertical descent route. Both frames
come from the exact first-family native marked twist on that affine. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualSignedProjPulledFrames EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (r : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U r).val
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev M := originalCobleDVRSecondExtendingAmbient K v d (d/6)
private abbrev H (U : (F K v).affineOpens) (r s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U r s
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev P (a : Ax.{u}) (j : Fin 2) : Cell.{u} := (a,ULift.up j)
private abbrev E (a : Ax.{u}) (j k : Fin 2) := C K v p_z (P a j)⊓C K v p_z (P a k)
private abbrev coord (j k : Fin 2) := Proj.awayToSection (grade K) (MvPolynomial.X j)
  (TauCeti.MvPolynomial.awayXRatio (R := K) j k)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

/-- Literal physical cell data with explicit actual native ambient
frame and included product section on the same chosen U and row r. -/
def originalCobleWExplicitSameAffineVerticalCellData
    (p : Cell.{u}) (U : (F K v).affineOpens) (r : actualReesIndex (I K v U))
    (e : O (V K v U r).toScheme ≅ (M K v d).restrict (V K v U r).ι)
    (b : OriginalCobleNativeExtendingProductSection K v U r d (d/6) e) :
    OriginalCobleWNativePhysicalCellFrameData K v p_z d p where
  affine := U
  index := r
  ambient := e
  included := b
  physical := C K v p_z p⊓(f K v)⁻¹ᵁ V K v U r
  inCell := inf_le_left
  inNative := inf_le_right

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_same_affine_single_physical_frame_read
    (p : Cell.{u}) (U : (F K v).affineOpens) (r : actualReesIndex (I K v U))
    (e : O (V K v U r).toScheme ≅ (M K v d).restrict (V K v U r).ι)
    (b : OriginalCobleNativeExtendingProductSection K v U r d (d/6) e)
    (T : (W K v).Opens)
    (hT : T≤(originalCobleWExplicitSameAffineVerticalCellData K v p_z d p U r e b).physical) :
    let A := originalCobleWExplicitSameAffineVerticalCellData K v p_z d p U r e b
    restrictNativeFrame (B K v d) (homOfLE hT)
      (originalCobleWNativePhysicalCellFrame K v p_z d p A) =
      originalCobleWNativeTargetFrameOnPhysicalOpen K v U r d (d/6) e b T
        (hT.trans A.inNative)
        (originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d (d/6) p.1.down T
          ((hT.trans A.inCell).trans inf_le_left)) :=
  original_Coble_W_native_physical_cell_frame_restrict K v p_z d p
    (originalCobleWExplicitSameAffineVerticalCellData K v p_z d p U r e b) T hT

end EPIPaperISexticProj.E0AlgebraicSpecialization
