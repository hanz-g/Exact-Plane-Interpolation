import EPIPaperISexticOriginalCobleWActualNamedSectionFrames
import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap

/-! Actual named model-only ambient section scalar equations. The
same literal vertical z^q and horizontal y^(6d+20t−38q) are defined
once, on the original actual Euler intersections. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Opposite AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.NativeRectangularHomFrame
open EPI.ActualNativeLaurentChartReadback EPI.SchemeNativeCoverFrameCocycle
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d t : ℕ)
private abbrev H (p p' : Cell.{u}) := C K v p_z p ⊓ C K v p_z p'
private abbrev M := nativeLinearHomModuleSheaf (A K v t) (B K v d)
private abbrev e (p : Cell.{u}) := originalCobleWNamedBidegreeCellFrame K v p_z
  (originalCobleWNativeExtendingHomDegree d t) (d/6) p.1.down p.2.down

def originalCobleWNamedVerticalAmbientScalar (a k l : Ax.{u}) :
    Γ(W K v,H K v p_z (a,k) (a,l)) :=
  (H K v p_z (a,k) (a,l)).topIso.hom
    (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down^(d/6)) :
      Γ((H K v p_z (a,k) (a,l)).toScheme,⊤))

def originalCobleWNamedHorizontalAmbientScalar (a a' l : Ax.{u}) :
    Γ(W K v,H K v p_z (a,l) (a',l)) :=
  (H K v p_z (a,l) (a',l)).topIso.hom
    (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down a'.down l.down^
      (originalCobleWNativeExtendingHomDegree d t)) :
      Γ((H K v p_z (a,l) (a',l)).toScheme,⊤))


end EPIPaperISexticProj.E0AlgebraicSpecialization
