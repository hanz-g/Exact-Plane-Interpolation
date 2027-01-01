import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Rigid bundled ring morphism and exact native Proj restriction laws.
The second-stage native computations use these laws without re-elaborating
the ambient grades or commutative ring instance at every occurrence. -/
namespace BiranII.ProjAwayLiteralWeightMaps
open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem literal_proj_away_product_restriction
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) [GradedRing G]
    (f g x : A) (hg : g ∈ G 1) (hx : x = f * g) (z : Away G f) :
    Proj.awayToSection G x (awayMap G hg hx z) =
      (Proj G).presheaf.map (homOfLE (Proj.basicOpen_mono G f x ⟨g,hx⟩)).op
        (Proj.awayToSection G f z) := by
  let C : CommRingCat.{u} := CommRingCat.of (Away G f)
  let D : CommRingCat.{u} := Γ(Proj G, Proj.basicOpen G x)
  let e : C ⟶ D := CommRingCat.ofHom (awayMap G hg hx) ≫ Proj.awayToSection G x
  let d : C ⟶ D := Proj.awayToSection G f ≫
    (Proj G).presheaf.map (homOfLE (Proj.basicOpen_mono G f x ⟨g,hx⟩)).op
  have he : e = d := Proj.awayMap_awayToSection (f := f) (g := g) (x := x) G hg hx
  have hz := congrArg (fun k : C ⟶ D => k.hom z) he
  exact hz

theorem bundled_ring_map_weighted_product
    {C D : CommRingCat.{u}} (f : C ⟶ D) (r y : C) (n : ℕ) :
    f.hom (r ^ n * y) = (f.hom r) ^ n * f.hom y :=
  (f.hom.map_mul (r ^ n) y).trans
    (congrArg (fun d : D => d * f.hom y) (f.hom.map_pow r n))

theorem bundled_ring_map_weighted_difference
    {C D : CommRingCat.{u}} (f : C ⟶ D) (x r y : C) (n : ℕ) :
    f.hom (x - r ^ n * y) = f.hom x - (f.hom r) ^ n * f.hom y :=
  (f.hom.map_sub x (r ^ n * y)).trans
    (congrArg (fun d : D => f.hom x - d) (bundled_ring_map_weighted_product f r y n))

end
end BiranII.ProjAwayLiteralWeightMaps
