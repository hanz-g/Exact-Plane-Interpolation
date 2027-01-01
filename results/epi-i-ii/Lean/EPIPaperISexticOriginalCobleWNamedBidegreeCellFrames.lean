import EPIPaperISexticOriginalCobleWNamedBidegreeLine
import EPIPaperISexticOriginalCobleDVRSecondWActualEulerCellCover
import EPIPaperISexticOriginalCobleDVRSecondWNativeBinaryXZUnit
import EPIActualNativeOpenTensorPairFrame

/-! Canonical frames of the genuine named site tensor on the literal
Euler cells. Both factors use the actual signed binary Proj generators
pulled along the original arrows. No overlap scalar or existence of
the Euler fibre projection is claimed in this module. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSignedProjPulledFrames
open BiranII.LiteralOpenTensorRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev O (S : Scheme.{u}) : S.Modules := SheafOfModules.unit S.ringCatSheaf

variable (p_z : W K v ⟶ Proj (grade K))
private abbrev U (i j : Fin 2) := originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev Y (h : ℤ) :=
  (pullback (originalCobleDVRSecondWToBinaryGamma K v)).obj (Proj.twistingSheaf (grade K) h)
private abbrev Z (q : ℕ) := (pullback p_z).obj (Proj.twistingSheaf (grade K) (q : ℤ))

def originalCobleWNamedBidegreeCellBaseFrame (h : ℤ) (i j : Fin 2) :
    O (U K v p_z i j).toScheme ≅ (Y K v h).restrict (U K v p_z i j).ι := by
  let p := originalCobleDVRSecondWToBinaryGamma K v
  let V := Proj.basicOpen (grade K) (MvPolynomial.X i)
  let e : O (p ⁻¹ᵁ V).toScheme ≅ (Y K v h).restrict (p ⁻¹ᵁ V).ι :=
    actualSignedProjPulledFrame (grade K) p (Y K v h) h (Iso.refl _)
      (originalCobleDVRSecondWBinaryLiteralDegreeOne K i) V le_rfl
  exact restrictNativeFrame (Y K v h)
    (homOfLE (show U K v p_z i j ≤ p ⁻¹ᵁ V from inf_le_left)) e

def originalCobleWNamedBidegreeCellFibreFrame (q : ℕ) (i j : Fin 2) :
    O (U K v p_z i j).toScheme ≅ (Z K v p_z q).restrict (U K v p_z i j).ι := by
  let V := Proj.basicOpen (grade K) (MvPolynomial.X j)
  let e : O (p_z ⁻¹ᵁ V).toScheme ≅ (Z K v p_z q).restrict (p_z ⁻¹ᵁ V).ι :=
    actualSignedProjPulledFrame (grade K) p_z (Z K v p_z q) (q : ℤ) (Iso.refl _)
      (originalCobleDVRSecondWBinaryLiteralDegreeOne K j) V le_rfl
  exact restrictNativeFrame (Z K v p_z q)
    (homOfLE (show U K v p_z i j ≤ p_z ⁻¹ᵁ V from inf_le_right)) e

/-- The literal tensor of the actual pulled generators on the same cell. -/
def originalCobleWNamedBidegreeCellFrame (h : ℤ) (q : ℕ) (i j : Fin 2) :
    O (U K v p_z i j).toScheme ≅
      (originalCobleWNamedBidegreeLine K v p_z h q).restrict (U K v p_z i j).ι := by
  let C := U K v p_z i j
  let eY : O C.toScheme ≅ (Y K v h).restrict C.ι :=
    originalCobleWNamedBidegreeCellBaseFrame K v p_z h i j
  let eZ : O C.toScheme ≅ (Z K v p_z q).restrict C.ι :=
    originalCobleWNamedBidegreeCellFibreFrame K v p_z q i j
  exact EPI.ActualSiteTensorSection.actualNativeOpenTensorPairFrame (Y K v h) (Z K v p_z q) C eY eZ

end EPIPaperISexticProj.E0AlgebraicSpecialization
