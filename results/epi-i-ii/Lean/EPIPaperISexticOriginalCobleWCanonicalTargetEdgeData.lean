import EPIPaperISexticOriginalCobleWCanonicalNativeHomBidegree
import EPIPaperISexticOriginalCobleWNamedBidegreeModelOverlap

noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {v : Fin 10 → K × K}
variable {p_z : W K v ⟶ Proj (grade K)} {d t : ℕ}

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev targetEdge (b : TargetFrames K v p_z d) (p p' : Cell.{u})
    (u : (EdgeRing (C := C K v p_z) p p')ˣ) : Prop :=
  let T := C K v p_z p ⊓ C K v p_z p'
  (restrictNativeFrame (B K v d) (homOfLE (show T ≤ C K v p_z p' from inf_le_right)) (b p')).hom =
    (O T.toScheme).globalSectionsSmul (↑u : Γ(T.toScheme,⊤)) ≫
      (restrictNativeFrame (B K v d) (homOfLE (show T ≤ C K v p_z p from inf_le_left)) (b p)).hom

/-- The actual chosen target restrictions on the Euler rectangle,
with the true model's literal projected ordered units. -/
structure OriginalCobleWCanonicalEulerTargetTransitions (b : TargetFrames K v p_z d) : Prop where
  vertical : ∀ a k l : Ax.{u}, targetEdge b (a,k) (a,l)
    (originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down ^ (d/6))
  horizontal : ∀ a b' l : Ax.{u}, targetEdge b (a,l) (b',l)
    (originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down b'.down l.down ^
      (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ)))


end EPIPaperISexticProj.E0AlgebraicSpecialization
