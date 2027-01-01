import EPI.SeamJacobianOpenSlice

/-! Relative dimension one on the chart inverting a nonzero partial derivative. -/
namespace EPI.Incidence.Coble.JacobianOpen
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.Copies (SpecOf)
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter (sheaf pull_spec)
open EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.RelativeCurve
variable {K : Type u} [Field K] {R : Type u} [CommRing R]
variable {X Y Z B : Scheme.{u}}
theorem tower {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    Copies.projection B C ≫ Copies.projection A B = Copies.projection A C := by
  rw [Copies.projection,Copies.projection,Copies.projection,
    ← Spec.map_comp,← CommRingCat.ofHom_comp,← IsScalarTower.algebraMap_eq]

set_option backward.isDefEq.respectTransparency false in
theorem smooth_slice (F : Bin K) (i : Fin 2) :
    SmoothOfRelativeDimension 1 (Copies.projection K (Slice F i)) := by
  rw [Copies.projection,HasRingHomProperty.Spec_iff (P:=@SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom,RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have p := MvPolynomial.isStandardSmoothOfRelativeDimension_localizationAway_pderiv F i
  rw [Fintype.card_fin] at p
  exact p

theorem smooth_at (F : Bin K) (i : Fin 2) (x : SpecOf (CoordinateRing F))
    (h : derivative F i ∉ x.asIdeal) :
    Good (Copies.projection K (CoordinateRing F)) x := by
  refine ⟨_,basic F i,basic_open F i,?_,?_⟩
  · change x ∈ (basic F i).opensRange
    rw [basic_range]
    exact h
  rw [basic,tower]
  exact smooth_slice F i

end
end EPI.Incidence.Coble.JacobianOpen
