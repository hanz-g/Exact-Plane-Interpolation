import EPI.SeamFiberEquationResult
import TauCeti.RingTheory.Smooth.Hypersurface

/-! Smoothness of relative dimension one near a point is invariant under passing to an open neighbourhood. -/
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
def Good (f : X ⟶ B) (x : X) :=
  ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i ∧
    SmoothOfRelativeDimension 1 (i ≫ f)

set_option backward.isDefEq.respectTransparency false in
theorem smooth {f : X ⟶ B} (h : ∀ x, Good f x) : SmoothOfRelativeDimension 1 f :=
  RadialChart.by_points (p:=@SmoothOfRelativeDimension 1) h

theorem push {f : X ⟶ B} (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)
    (h : Good (j ≫ f) y) : Good f (j y) := by
  obtain ⟨Z,i,a,⟨z,rfl⟩,t⟩ := h
  exact ⟨Z,i ≫ j,inferInstance,⟨z,rfl⟩,by rw [Category.assoc];exact t⟩

theorem pull {f : X ⟶ B} (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)
    (h : Good f (j y)) : Good (j ≫ f) y := by
  obtain ⟨Z,i,a,t,b⟩ := h
  refine ⟨_,pullback.fst j i,inferInstance,?_,?_⟩
  · rw [BlowCenter.over_range (IsPullback.of_hasPullback j i).flip]
    exact t
  rw [← Category.assoc,pullback.condition,Category.assoc]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (pullback.snd j i ≫ i ≫ f))

end
end EPI.Incidence.Coble.JacobianOpen
