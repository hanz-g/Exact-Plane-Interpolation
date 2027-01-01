import EPI.SeamPlaneBaseRead

/-! The Proj map is coefficient extension on every standard chart, and the chart square is cartesian. -/
namespace EPI.Incidence.Coble.PlaneBase
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open TauCeti.MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
open EPI.Incidence.Coble.ProjCoordinates
open EPI.Incidence.Coble.Copies (SpecOf)
variable {R S : Type u} [CommRing R] [CommRing S] {n : ℕ}
variable {i k : Fin (n+1)}
variable (σ : R →+* S)
theorem as_lift (i : Fin (n+1)) {p : MvPolynomial (Fin (n+1)) S} (t : p = X i)
    (l : p ∈ graded S n 1) (h : IsUnit ((ProjCoordinates.dehom S i).toRingHom p)) :
    inclusion S i =
      Spec.map (CommRingCat.ofHom (Away.lift (graded S n) (ProjCoordinates.dehom S i).toRingHom h)) ≫
        Proj.awayι (graded S n) p l one_pos := by
  subst p
  rfl

abbrev affine (n : ℕ) :
    SpecOf (MvPolynomial (Fin n) S) ⟶ SpecOf (MvPolynomial (Fin n) R) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map σ))

theorem chart (i : Fin (n+1)) :
    inclusion S i ≫ project σ n = affine σ n ≫ inclusion R i := by
  have l := (PlaneBase.coeff σ n).map_mem (lin R i)
  have h : IsUnit ((ProjCoordinates.dehom S i).toRingHom (PlaneBase.coeff σ n (X i))) :=
    by rw [coeff_X];exact dehom_unit S i
  rw [as_lift i (coeff_X σ i) l h,project,Category.assoc,Proj.awayι_comp_map,
    ← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,Away.lift_comp_map]
  change _ = Spec.map (CommRingCat.ofHom _) ≫
    Spec.map (CommRingCat.ofHom (affineRead R i)) ≫ _
  rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,compatibility σ i h]
  rfl

theorem chart_square (i : Fin (n+1)) :
    IsPullback (affine σ n) (inclusion S i) (inclusion R i) (project σ n) :=
  IsOpenImmersion.isPullback _ _ _ _ (chart σ i) (standard σ i)

end
end EPI.Incidence.Coble.PlaneBase
