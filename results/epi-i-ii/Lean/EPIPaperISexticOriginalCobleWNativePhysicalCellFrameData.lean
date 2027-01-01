import EPIPaperISexticOriginalCobleDVRSecondWNativeTargetPhysicalFrame
import EPIPaperISexticOriginalCobleDVRSecondWCanonicalAmbientPhysicalFrameReadback
import EPIPaperISexticOriginalCobleWNativeHomGeometry

/-! The actual target frame candidate on a physical smaller open of
one original Euler cell is not a free frame variable. It is the
original included product section for a true native Rees index,
normalized by the canonical actual signed Γ ambient frame on that
same physical open. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII AlgebraicGeometry.Scheme.Modules
open EPIPaperISexticProj OriginalWNativeHomGeometry
open EPIPaperI.CobleSecondBlowupChart EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev P (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev M := originalCobleDVRSecondExtendingAmbient K v d (d/6)
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v

structure OriginalCobleWNativePhysicalCellFrameData (p : Cell.{u}) where
  affine : (F K v).affineOpens
  index : actualReesIndex (I K v affine)
  ambient : O (P K v affine index).toScheme ≅ (M K v d).restrict (P K v affine index).ι
  included : OriginalCobleNativeExtendingProductSection K v affine index d (d/6) ambient
  physical : (W K v).Opens
  inCell : physical ≤ C K v p_z p
  inNative : physical ≤ (f K v) ⁻¹ᵁ P K v affine index

def originalCobleWNativePhysicalCellFrame (p : Cell.{u})
    (D : OriginalCobleWNativePhysicalCellFrameData K v p_z d p) :
    FrameAt (B K v d) D.physical :=
  originalCobleWNativeTargetFrameOnPhysicalOpen K v D.affine D.index d (d/6)
    D.ambient D.included D.physical D.inNative
    (originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d (d/6) p.1.down D.physical
      (D.inCell.trans inf_le_left))

end EPIPaperISexticProj.E0AlgebraicSpecialization
