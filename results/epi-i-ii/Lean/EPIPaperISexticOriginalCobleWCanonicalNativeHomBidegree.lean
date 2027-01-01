import EPIPaperISexticOriginalCobleWNativeHomGeometry

/-! The literal original W native Hom has named bidegree (6d+20t−38q,q)
using the same original selected target frames and actual edge units.
The generic native gluer and fixed module/frame realization are already
separate proofs. -/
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

structure OriginalCobleWCanonicalEulerHomTransitions (b : TargetFrames K v p_z d) where
  verticalUnit : ∀ a k l : Ax.{u}, (EdgeRing (C := C K v p_z) (a,k) (a,l))ˣ
  horizontalUnit : ∀ a a' l : Ax.{u}, (EdgeRing (C := C K v p_z) (a,l) (a',l))ˣ
  vertical : ∀ a k l, Edge (frames K v p_z d t b) (a,k) (a,l) 1
    ((verticalUnit a k l)^(d/6)) ((verticalUnit a k l)^(d/6))
  horizontal : ∀ a a' l, Edge (frames K v p_z d t b) (a,l) (a',l)
    ((horizontalUnit a a' l)^(-((20*t : ℕ) : ℤ)))
    ((horizontalUnit a a' l)^(6*(d : ℤ)-38*((d/6 : ℕ) : ℤ)))
    ((horizontalUnit a a' l)^(originalCobleWNativeExtendingHomDegree d t))

private theorem horizontalUnitQuotient {S : Type u} [CommRing S] (y : Sˣ) (d t : ℕ) :
    (y^(-((20*t : ℕ) : ℤ)))⁻¹ * y^(6*(d : ℤ)-38*((d/6 : ℕ) : ℤ)) =
      y^(originalCobleWNativeExtendingHomDegree d t) := by
  rw [← zpow_neg, ← zpow_add]
  apply congrArg (fun n : ℤ => y^n)
  dsimp [originalCobleWNativeExtendingHomDegree]
  ring

def originalCobleWNativeHomIsoCanonicalNamedBidegree
    (b : TargetFrames K v p_z d)
    (h : OriginalCobleWCanonicalEulerHomTransitions (t := t) b) :
    nativeLinearHomModuleSheaf (A K v t) (B K v d) ≅ D K v p_z d t :=
  glue (frames K v p_z d t b) (lift_cover K v p_z) (mixed K v p_z)
    (fun a k l => ⟨_,_,_,h.vertical a k l, by rw [inv_one,one_mul]⟩)
    (fun a a' l => ⟨_,_,_,h.horizontal a a' l,horizontalUnitQuotient (h.horizontalUnit a a' l) d t⟩)

end EPIPaperISexticProj.E0AlgebraicSpecialization
