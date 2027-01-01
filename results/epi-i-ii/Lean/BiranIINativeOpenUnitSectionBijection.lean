import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Actual pullback of native sections along an open inclusion, on
a contained ambient open, is a bijection. The map is the genuine
adjunction unit, not a replacement open restriction. -/
namespace BiranII.NativeOpenUnitSectionBijection
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_open_unit_section_bijective
    {X : Scheme.{u}} (U V : X.Opens) (hVU : V ≤ U) (M : X.Modules) :
    Function.Bijective (((pullbackPushforwardAdjunction U.ι).unit.app M).app V) := by
  let i : U.toScheme ⟶ X := U.ι
  let W : X.Opens := i ''ᵁ (i ⁻¹ᵁ V)
  let α := ((restrictAdjunction i).unit.app M).app V
  let b := ((pushforward i).map ((restrictFunctorIsoPullback i).hom.app M)).app V
  have he : W = V :=
    (i.image_preimage_eq_opensRange_inf V).trans
      ((congrArg (fun Z : X.Opens => Z ⊓ V) U.opensRange_ι).trans (inf_eq_right.mpr hVU))
  let j : W ⟶ V := homOfLE (i.image_preimage_le V)
  have hj : j = eqToHom he := Subsingleton.elim _ _
  let _ : IsIso j := by rw [hj]; infer_instance
  have hA : Function.Bijective α := by
    rw [show α = M.presheaf.map j.op from restrictAdjunction_unit_app_app i M V]
    exact ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)
  have hB : Function.Bijective b := ConcreteCategory.bijective_of_isIso b
  have hUnit : (restrictAdjunction i).unit.app M ≫
      (pushforward i).map ((restrictFunctorIsoPullback i).hom.app M) =
      (pullbackPushforwardAdjunction i).unit.app M :=
    (restrictAdjunction i).unit_leftAdjointUniq_hom_app (pullbackPushforwardAdjunction i) M
  have hRead : (fun x => b (α x)) =
      (fun x : Γ(M,V) => ((pullbackPushforwardAdjunction i).unit.app M).app V x) :=
    funext fun s => congrArg
      (fun q : M ⟶ (pushforward i).obj ((pullback i).obj M) => q.app V s) hUnit
  exact (congrArg Function.Bijective hRead).mp (hB.comp hA)

end
end BiranII.NativeOpenUnitSectionBijection
