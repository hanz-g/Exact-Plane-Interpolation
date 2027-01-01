import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-! A field-valued point at the actual generic point of an integral
scheme factors through its literal generic local spectrum. Its
induced map of function fields is an actual embedding, and the
original morphism is flat. This is exactly the base change needed
on a fixed countable parameter model, without requiring arbitrary
nonflat base change of a marked blowup. -/
namespace BiranII.NativeGenericFieldPointFlat
open AlgebraicGeometry CategoryTheory TopologicalSpace
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_generic_field_point_flat
    {T : Scheme.{u}} [IsIntegral T] {K : Type u} [Field K]
    (g : Spec (.of K) ⟶ T)
    (hg : g (genericPoint (Spec (.of K))) = genericPoint T) :
    Flat g ∧
      ∃ φ : T.functionField ⟶ CommRingCat.of K,
        Function.Injective φ ∧
        Spec.map φ ≫ T.fromSpecStalk (genericPoint T) = g := by
  let _ : IsDominant g := isDominant_iff_genericPoint_eq.mpr hg
  let X := Spec (.of K)
  let s : Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)
  let _ : IsIso s := inferInstanceAs
    (IsIso ((Spec (.of K)).fromSpecStalk (genericPoint (Spec (.of K)))))
  let a : Spec (.of K) ⟶ Spec T.functionField :=
    inv s ≫ Spec.map g.functionFieldMap
  let φ : T.functionField ⟶ CommRingCat.of K := Spec.preimage a
  have hφ : Spec.map φ = a := Spec.map_preimage a
  have hNaturality : Spec.map g.functionFieldMap ≫ T.fromSpecStalk (genericPoint T) = s ≫ g :=
    g.SpecMap_functionFieldMap_fromSpecStalk
  have hFact : Spec.map φ ≫ T.fromSpecStalk (genericPoint T) = g := by
    rw [hφ]
    change (inv s ≫ Spec.map g.functionFieldMap) ≫ T.fromSpecStalk (genericPoint T) = _
    rw [Category.assoc,hNaturality,IsIso.inv_hom_id_assoc]
  let _ : Algebra T.functionField K := φ.hom.toAlgebra
  have hFlatφ : φ.hom.Flat :=
    RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat T.functionField K)
  let _ : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr hFlatφ
  let _ : Flat (T.fromSpecStalk (genericPoint T)) := inferInstance
  exact ⟨hFact ▸ inferInstanceAs
      (Flat (Spec.map φ ≫ T.fromSpecStalk (genericPoint T))),φ,φ.hom.injective,hFact⟩

end
end BiranII.NativeGenericFieldPointFlat
