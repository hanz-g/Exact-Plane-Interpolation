import EPIPaperISexticOriginalCobleWNativePhysicalAtlas
import EPIPaperISexticOriginalCobleWNativePhysicalCellEdgeGluing
import EPIPaperISexticOriginalCobleWCanonicalNativeHomBidegree
import EPIPaperISexticOriginalCobleWCanonicalSourceEdges

/-! The two exact actual edge readback fields are separated from
the already constructed physical atlas frames. No endpoint or
scalar is altered from the original Hom comparison. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.NativeRectangularHomFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
variable (p_z : W K v ⟶ Proj (grade K)) (d : ℕ)

private abbrev H (p p' : Cell.{u}) := C K v p_z p⊓C K v p_z p'
structure OriginalCobleWNativePhysicalAtlasEdges
    (S : OriginalCobleWNativePhysicalAtlas.{u,w} K v p_z d) where
  vertical : ∀ (a k l : Ax.{u}),
    OriginalCobleWNativePhysicalEdgeReadback K v p_z d S.ι S.L (a,k) (a,l)
      (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z a.down k.down l.down ^ (d/6)) :
        Γ((H K v p_z (a,k) (a,l)).toScheme,⊤))
  horizontal : ∀ (a b l : Ax.{u}),
    OriginalCobleWNativePhysicalEdgeReadback K v p_z d S.ι S.L (a,l) (b,l)
      (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z a.down b.down l.down ^
        (6*(d : ℤ)-38*((d/6 : ℕ) : ℤ))) : Γ((H K v p_z (a,l) (b,l)).toScheme,⊤))


end EPIPaperISexticProj.E0AlgebraicSpecialization
