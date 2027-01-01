import BiranIINativeGenericFieldPointFlat
import BiranIINativeCountableFunctionField
import BiranIINativeCountableIndependentOrbit
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Any two actual generic field points of the same integral
locally-finite-type scheme over a countable field are conjugate
under a field isomorphism if both fields are algebraically closed,
uncountable and have equal cardinalities. Both literal generic
function-field embeddings are retained and the scheme-map equality
is exact. The theorem neither descends an arbitrary original
scheme nor proves numerical invariance of all line bundles. -/
namespace BiranII.NativeGenericFieldPointConjugacy
open AlgebraicGeometry CategoryTheory TopologicalSpace Cardinal
open scoped Cardinal
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_generic_field_point_conjugacy
    (k K L : Type u) [Field k] [Countable k] [Field K] [Field L]
    [IsAlgClosed K] [IsAlgClosed L] [Uncountable K] (hKL : #K = #L)
    {T : Scheme.{u}} [IsIntegral T] (p : T ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (gK : Spec (.of K) ⟶ T) (gL : Spec (.of L) ⟶ T)
    (hK : gK (genericPoint (Spec (.of K))) = genericPoint T)
    (hL : gL (genericPoint (Spec (.of L))) = genericPoint T) :
    ∃ (φK : T.functionField ⟶ CommRingCat.of K)
        (φL : T.functionField ⟶ CommRingCat.of L) (e : K ≃+* L),
      Function.Injective φK ∧ Function.Injective φL ∧
      Spec.map φK ≫ T.fromSpecStalk (genericPoint T) = gK ∧
      Spec.map φL ≫ T.fromSpecStalk (genericPoint T) = gL ∧
      φK ≫ CommRingCat.ofHom e.toRingHom = φL ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ gK = gL := by
  obtain ⟨_,φK,hInK,hφK⟩ :=
    BiranII.NativeGenericFieldPointFlat.actual_native_generic_field_point_flat gK hK
  obtain ⟨_,φL,hInL,hφL⟩ :=
    BiranII.NativeGenericFieldPointFlat.actual_native_generic_field_point_flat gL hL
  let _ : Countable T.functionField :=
    BiranII.NativeCountableFunctionField.actual_native_countable_function_field k p
  let _ : Algebra T.functionField K := φK.hom.toAlgebra
  let _ : Algebra T.functionField L := φL.hom.toAlgebra
  have hA : AlgebraicIndependent T.functionField (fun _ : ULift.{u} (Fin 0) => (0 : K)) :=
    algebraicIndependent_empty_type_iff.mpr (algebraMap T.functionField K).injective
  have hB : AlgebraicIndependent T.functionField (fun _ : ULift.{u} (Fin 0) => (0 : L)) :=
    algebraicIndependent_empty_type_iff.mpr (algebraMap T.functionField L).injective
  obtain ⟨e,_⟩ := BiranII.NativeCountableIndependentOrbit.actual_countable_independent_orbit
    T.functionField K L hKL (ULift.{u} (Fin 0)) (fun _ => 0) (fun _ => 0) hA hB
  let E : CommRingCat.of K ⟶ CommRingCat.of L := CommRingCat.ofHom e.toRingEquiv.toRingHom
  have hComp : φK ≫ E = φL := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change e (φK.hom z) = φL.hom z
    exact e.commutes z
  refine ⟨φK,φL,e.toRingEquiv,hInK,hInL,hφK,hφL,hComp,?_⟩
  change Spec.map E ≫ gK = gL
  calc
    _ = Spec.map E ≫ (Spec.map φK ≫ T.fromSpecStalk (genericPoint T)) :=
      congrArg (fun a : Spec (.of K) ⟶ T => Spec.map E ≫ a) hφK.symm
    _ = (Spec.map E ≫ Spec.map φK) ≫ T.fromSpecStalk (genericPoint T) :=
      (Category.assoc _ _ _).symm
    _ = Spec.map (φK ≫ E) ≫ T.fromSpecStalk (genericPoint T) := by
      rw [Spec.map_comp]
    _ = Spec.map φL ≫ T.fromSpecStalk (genericPoint T) :=
      congrArg (fun a : T.functionField ⟶ CommRingCat.of L =>
        Spec.map a ≫ T.fromSpecStalk (genericPoint T)) hComp
    _ = gL := hφL

end
end BiranII.NativeGenericFieldPointConjugacy
