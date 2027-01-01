import BiranIINativeBezoutFlatInjections
import TauCeti.RingTheory.ReesAlgebra.Grading
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The actual native Rees Proj is flat OVER the fixed Bezout-domain
ground whenever its affine base is ground-flat. This is NOT flatness
over the blown-up base. The native homogeneous localization sits inside
the true ordinary localization of the true Rees subalgebra. -/
namespace BiranII.NativeBezoutFlatRees
open AlgebraicGeometry CategoryTheory
open BiranII.NativeBezoutFlatInjections
open reesAlgebra HomogeneousLocalization
set_option autoImplicit false
noncomputable section
universe u v

variable {P : Type u} [CommRing P] [IsDomain P] [IsBezout P]
variable {A : Type v} [CommRing A] (f : P →+* A) (I : Ideal A)

theorem actual_native_rees_coefficient_flat_over_bezout (hf : f.Flat) :
    ((algebraMap A (reesAlgebra I)).comp f).Flat := by
  let j : (reesAlgebra I) →+* Polynomial A := (reesAlgebra I).val.toRingHom
  exact actual_flat_ringhom_of_injective_comp_over_bezout
    ((algebraMap A (reesAlgebra I)).comp f) j Subtype.val_injective
    (actual_flat_polynomial_constant_comp_over_bezout f hf)

set_option backward.isDefEq.respectTransparency false in
theorem actual_native_rees_away_flat_over_bezout (hf : f.Flat)
    (z : reesAlgebra I) :
    ((algebraMap A (Away (grade I) z)).comp f).Flat := by
  let R' := reesAlgebra I
  let H := HomogeneousLocalization.Away (grade I) z
  let L := Localization.Away z
  let instH : CommRing H := inferInstanceAs (CommRing (HomogeneousLocalization.Away (grade I) z))
  let instL : CommRing L := inferInstanceAs (CommRing (Localization.Away z))
  let _ : CommRing H := instH
  let _ : CommRing L := instL
  let j : @RingHom H L instH.toCommSemiring.toNonAssocSemiring
      instL.toCommSemiring.toNonAssocSemiring := algebraMap H L
  have hR : ((algebraMap A R').comp f).Flat :=
    actual_native_rees_coefficient_flat_over_bezout f I hf
  have hL := RingHom.Flat.holdsForLocalizationAway (Localization.Away z) z
  have hReal := RingHom.Flat.comp hR hL
  have hMap : j.comp ((algebraMap A H).comp f) =
      (algebraMap R' L).comp ((algebraMap A R').comp f) := by
    ext p
    calc
      _ = algebraMap A L (f p) := HomogeneousLocalization.val_algebraMap (grade I) (Submonoid.powers z) (f p)
      _ = _ := IsScalarTower.algebraMap_apply A R' L (f p)
  have hInject : Function.Injective j := HomogeneousLocalization.val_injective (Submonoid.powers z)
  exact @actual_flat_ringhom_of_injective_comp_over_bezout P _ _ _ H instH L instL
    ((algebraMap A H).comp f) j hInject (by rw [hMap]; exact hReal)

theorem actual_native_rees_proj_flat_over_bezout
    {P A : Type u} [CommRing P] [IsDomain P] [IsBezout P] [CommRing A]
    (f : P →+* A) (I : Ideal A) (hf : f.Flat) :
    Flat (Proj.toSpecCoeff (R := A) (grade I) ≫ Spec.map (CommRingCat.ofHom f)) := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{u}) (Q := @RingHom.Flat)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat.{u})
    (Proj.affineOpenCover (grade I)).openCover).mpr ?_
  intro x
  let z : reesAlgebra I := x.2
  have hz : z ∈ grade I (x.1 : ℕ) := x.2.property
  have hp : 0 < (x.1 : ℕ) := x.1.property
  change Flat (Proj.awayι (grade I) z hz hp ≫
    (Proj.toSpecCoeff (R := A) (grade I) ≫ Spec.map (CommRingCat.ofHom f)))
  rw [← Category.assoc,Proj.awayι_toSpecCoeff,← Spec.map_comp,← CommRingCat.ofHom_comp,
    Flat.SpecMap_iff]
  exact actual_native_rees_away_flat_over_bezout f I hf z

end
end BiranII.NativeBezoutFlatRees
