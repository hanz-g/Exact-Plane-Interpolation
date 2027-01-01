import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! Literal structure-ring readback on an actual affine refinement.
Both nested open restriction and further polynomial localization
commute with the same genuine chart arrow. -/
noncomputable section
namespace EPI.ActualAffineRefinementCoefficientNaturality
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

def actualRefinementCoefficient {X : Scheme.{u}} {R : Type u} [CommRing R]
    (U : X.Opens) (g : Spec (CommRingCat.of R) ⟶ U.toScheme) : Γ(X,U) →+* R :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp g.appTop.hom).comp U.topIso.inv.hom

theorem actual_refinement_coefficient_nested_open
    {X : Scheme.{u}} {R : Type u} [CommRing R] {U V : X.Opens} (h : U ≤ V)
    (g : Spec (CommRingCat.of R) ⟶ U.toScheme) (a : Γ(X,V)) :
    actualRefinementCoefficient V (g ≫ X.homOfLE h) a =
      actualRefinementCoefficient U g (X.presheaf.map (homOfLE h).op a) := by
  let E := Scheme.ΓSpecIso (CommRingCat.of R)
  have hComp := ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop g (X.homOfLE h)) (V.topIso.inv a)
  change (g ≫ X.homOfLE h).appTop (V.topIso.inv a) =
    g.appTop ((X.homOfLE h).appTop (V.topIso.inv a)) at hComp
  have hU := Scheme.homOfLE_appTop_topIso_inv h a
  change E.hom ((g ≫ X.homOfLE h).appTop (V.topIso.inv a)) =
    E.hom (g.appTop (U.topIso.inv (X.presheaf.map (homOfLE h).op a)))
  exact (congrArg E.hom hComp).trans (congrArg (fun z => E.hom (g.appTop z)) hU)

theorem actual_refinement_coefficient_precompose_Spec_map
    {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
    (U : X.Opens) (g : Spec (CommRingCat.of R) ⟶ U.toScheme)
    (ρ : R →+* S) (a : Γ(X,U)) :
    actualRefinementCoefficient U (Spec.map (CommRingCat.ofHom ρ) ≫ g) a =
      ρ (actualRefinementCoefficient U g a) := by
  let E := Scheme.ΓSpecIso (CommRingCat.of S)
  let k := CommRingCat.ofHom ρ
  have hComp := ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (Spec.map k) g) (U.topIso.inv a)
  have hNat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality k) (g.appTop (U.topIso.inv a))
  exact (congrArg E.hom hComp).trans hNat

end EPI.ActualAffineRefinementCoefficientNaturality
