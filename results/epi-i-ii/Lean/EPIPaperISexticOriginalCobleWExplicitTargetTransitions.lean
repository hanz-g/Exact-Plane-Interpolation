import EPIPaperISexticOriginalCobleWCanonicalNativeHomBidegree
import EPIPaperISexticOriginalCobleWCanonicalSourceEdges

/-! Separate all canonical transition algebra from the choice of atlas
frames. The target frame family is an opaque explicit b, not a
dependent Classical.choose of an expanded physical cover. Only the
two true target edge identities remain; original source and named
model edge computations are the already strict providers. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev H (p p' : Cell.{u}) := C K v p_z p⊓C K v p_z p'
private abbrev vUnit (a k l : Ax.{u}) :=
  originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down
private abbrev hUnit (a b l : Ax.{u}) :=
  originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down b.down l.down

def OriginalCobleWExplicitTargetEdge (b : TargetFrames K v p_z d)
    (p p' : Cell.{u}) (r : Γ((H K v p_z p p').toScheme,⊤)) : Prop :=
  (restrictNativeFrame (B K v d) (homOfLE (inf_le_right : H K v p_z p p'≤C K v p_z p')) (b p')).hom =
    (O (H K v p_z p p').toScheme).globalSectionsSmul r ≫
      (restrictNativeFrame (B K v d) (homOfLE (inf_le_left : H K v p_z p p'≤C K v p_z p)) (b p)).hom

structure OriginalCobleWExplicitTargetTransitions (b : TargetFrames K v p_z d) : Prop where
  vertical : ∀ a k l : Ax.{u}, OriginalCobleWExplicitTargetEdge K v p_z d b (a,k) (a,l)
    (↑(vUnit K v p_z a k l^(d/6)) : Γ((H K v p_z (a,k) (a,l)).toScheme,⊤))
  horizontal : ∀ a a' l : Ax.{u}, OriginalCobleWExplicitTargetEdge K v p_z d b (a,l) (a',l)
    (↑(hUnit K v p_z a a' l^(6*(d : ℤ)-38*((d/6 : ℕ) : ℤ))) :
      Γ((H K v p_z (a,l) (a',l)).toScheme,⊤))

end EPIPaperISexticProj.E0AlgebraicSpecialization
