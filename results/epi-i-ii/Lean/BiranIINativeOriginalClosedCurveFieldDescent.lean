import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Original Proposition 2.1: once the actual closed subscheme
ideal descends through the native field square, its descended closed
subscheme is genuinely integral and retains Krull dimension. This
uses faithfully flat native stalks and the same actual schematic
base change, not a reduced support replacement. -/
namespace BiranII.NativeOriginalClosedCurveFieldDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_closed_curve_field_descent
    (E K : Type u) [Field E] [Field K] [Algebra E K]
    {Y Z : Scheme.{u}} (pY : Y ⟶ Spec (CommRingCat.of E))
    (pZ : Z ⟶ Spec (CommRingCat.of K)) (g : Z ⟶ Y)
    [LocallyOfFiniteType pY]
    (H : IsPullback g pZ pY (Spec.map (CommRingCat.ofHom (algebraMap E K))))
    (J : Y.IdealSheafData) (I : Z.IdealSheafData) (hI : I = J.comap g)
    [IsIntegral I.subscheme] :
    IsIntegral J.subscheme ∧
      topologicalKrullDim J.subscheme = topologicalKrullDim I.subscheme := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap E K))
  let _ : Flat a := inferInstanceAs (Flat (Spec.algebraMap E K))
  let _ : Surjective a := inferInstanceAs (Surjective (Spec.algebraMap E K))
  let v : I.subscheme ⟶ J.subscheme :=
    Scheme.IdealSheafData.subschemeMap I J g (hI ▸ J.le_map_comap g)
  have H' : IsPullback v (I.subschemeι ≫ pZ) (J.subschemeι ≫ pY) a :=
    Scheme.IdealSheafData.isPullback_subschemeMap_of_eq hI H
  let _ : Flat v := MorphismProperty.of_isPullback (P := @Flat) H'.flip
    (inferInstanceAs (Flat a))
  let _ : Surjective v := MorphismProperty.of_isPullback (P := @Surjective) H'.flip
    (inferInstanceAs (Surjective a))
  let _ : IrreducibleSpace J.subscheme := v.surjective.irreducibleSpace v.continuous
  have hRed (y : J.subscheme) : _root_.IsReduced (J.subscheme.presheaf.stalk y) := by
    obtain ⟨x,rfl⟩ := v.surjective y
    exact isReduced_of_injective (v.stalkMap x).hom
      (v.faithfullyFlat_stalkMap x (Flat.stalkMap v x)).injective
  let _ : ∀ y : J.subscheme, _root_.IsReduced (J.subscheme.presheaf.stalk y) := hRed
  let _ : IsReduced J.subscheme := isReduced_of_isReduced_stalk J.subscheme
  let _ : IsIntegral J.subscheme := isIntegral_of_irreducibleSpace_of_isReduced J.subscheme
  let _ : LocallyOfFiniteType (J.subschemeι ≫ pY) := inferInstance
  exact ⟨inferInstance,(topologicalKrullDim_eq_of_isPullback_Spec_map_of_field H').symm⟩

end
end BiranII.NativeOriginalClosedCurveFieldDescent
