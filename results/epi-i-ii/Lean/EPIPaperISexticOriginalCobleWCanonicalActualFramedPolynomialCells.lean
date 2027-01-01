import EPIPaperISexticOriginalCobleWCanonicalActualTargetFrames
import EPIPaperISexticOriginalCobleDVRSecondActualEulerFramedPolynomialCells

/-! The strict native four actual polynomial cells now use the
canonical actual target frame selected by the original physical atlas,
and the exact same previously strict original source frame. The actual
polynomial rings and original arrows are not changed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K

def originalCobleWCanonicalActualFramedPolynomialCell (d t : ℕ) (p : Cell.{u}) :
    OriginalCobleActualWPolynomialFrameChart K (v K) d t :=
  originalCobleDVRSecondActualEulerFramedPolynomialCell K d t
    (originalCobleWCanonicalActualTargetFrames K d) p

theorem original_Coble_W_canonical_actual_framed_polynomial_cell_arrow
    (d t : ℕ) (p : Cell.{u}) :
    let P := originalCobleWCanonicalActualFramedPolynomialCell K d t p
    P.affine.inv ≫ P.U.ι = originalCobleDVRSecondActualEulerPolynomialCell K p.1.down p.2.down :=
  original_Coble_actual_Euler_framed_cell_arrow K d t (originalCobleWCanonicalActualTargetFrames K d) p

end EPIPaperISexticProj.E0AlgebraicSpecialization
