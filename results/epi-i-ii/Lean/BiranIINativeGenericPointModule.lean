import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Use the genuine generic point of the same integral scheme, with
its actual function field. The pushforward of ANY module on this
one-point spectrum has surjective restriction maps. This proves the
elementary section property needed for a flasque row, but imports
no derived cohomology or flasque-acyclicity theorem. -/
namespace BiranII.NativeGenericPointModule
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

abbrev nativeGenericPointArrow (X : Scheme.{u}) [IsIntegral X] :
    Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

theorem actual_native_generic_preimage_top (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [hU : Nonempty U] :
    nativeGenericPointArrow X ⁻¹ᵁ U = ⊤ := by
  have hη : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by
    simpa using hU)
  apply top_unique
  intro x _
  let _ : Subsingleton ↥(Spec X.functionField) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
  have hx : x = IsLocalRing.closedPoint X.functionField := Subsingleton.elim _ _
  change nativeGenericPointArrow X x ∈ U
  rw [hx]
  change X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint X.functionField) ∈ U
  rw [Scheme.fromSpecStalk_closedPoint]
  exact hη

theorem actual_native_generic_coeff_injective (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [hU : Nonempty U] :
    Function.Injective ((nativeGenericPointArrow X).app U) := by
  let j := nativeGenericPointArrow X
  let W := j ⁻¹ᵁ U
  let a : W ⟶ ⊤ := homOfLE le_top
  have hη : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by
    simpa using hU)
  have ha : a = eqToHom (actual_native_generic_preimage_top X U) := Subsingleton.elim _ _
  let _ : IsIso a := by rw [ha]; infer_instance
  have h : j.app U = X.presheaf.germ U (genericPoint X) hη ≫
      (Scheme.ΓSpecIso X.functionField).inv ≫ (Spec X.functionField).presheaf.map a.op :=
    Scheme.fromSpecStalk_app (X := X) hη
  rw [h]
  exact ((ConcreteCategory.bijective_of_isIso ((Spec X.functionField).presheaf.map a.op)).injective.comp
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso X.functionField).inv).injective).comp
      (germ_injective_of_isIntegral X (genericPoint X) hη)

theorem actual_native_generic_direct_image_restriction_surjective
    (X : Scheme.{u}) [IsIntegral X] (N : (Spec X.functionField).Modules)
    {U V : X.Opens} (f : V ⟶ U) :
    Function.Surjective (((pushforward (nativeGenericPointArrow X)).obj N).presheaf.map f.op) := by
  let j := nativeGenericPointArrow X
  let g : (j ⁻¹ᵁ V) ⟶ (j ⁻¹ᵁ U) := (Opens.map j.base).map f
  change Function.Surjective (N.presheaf.map g.op)
  by_cases hV : Nonempty V
  · let _ : Nonempty V := hV
    let _ : Nonempty U := ⟨⟨(Classical.choice hV).val,f.le (Classical.choice hV).property⟩⟩
    have hEq : j ⁻¹ᵁ V = j ⁻¹ᵁ U :=
      (actual_native_generic_preimage_top X V).trans (actual_native_generic_preimage_top X U).symm
    have hg : g = eqToHom hEq := Subsingleton.elim _ _
    let _ : IsIso g := by rw [hg]; infer_instance
    exact (ConcreteCategory.bijective_of_isIso (N.presheaf.map g.op)).surjective
  · intro t
    refine ⟨0,?_⟩
    apply TopCat.Presheaf.IsSheaf.section_ext N.isSheaf
    intro x hx
    exact (hV ⟨⟨j x,hx⟩⟩).elim

end
end BiranII.NativeGenericPointModule
