import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Products

/-! Actual scheme-module product sections, with the literal categorical projection maps. This is
the general coordinate comparison underlying pinned TauCeti.Modules.Products; no import of that
head or other derived library is required. -/
namespace BiranII.NativeModuleProductSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v
theorem actual_native_module_product_sections_bijective
    {X : Scheme.{u}} {ι : Type v} [Small.{u} ι] (F : ι → X.Modules)
    [HasProduct F] (U : X.Opens) :
    Function.Bijective (fun s : Γ(∏ᶜ F,U) => fun i => (Pi.π F i).app U s) := by
  let G : X.Modules ⥤ Type u :=
    toPresheaf X ⋙ (evaluation (Opens X)ᵒᵖ Ab.{u}).obj (Opposite.op U) ⋙ CategoryTheory.forget Ab
  have : PreservesLimitsOfSize.{u,u}
      ((evaluation (Opens X)ᵒᵖ Ab.{u}).obj (Opposite.op U) ⋙ CategoryTheory.forget Ab.{u}) :=
    comp_preservesLimits _ _
  have : PreservesLimitsOfSize.{u,u} G := comp_preservesLimits _ _
  have : PreservesLimitsOfShape (Discrete ι) G :=
    preservesLimitsOfShape_of_equiv (Discrete.equivalence (equivShrink.{u} ι).symm) G
  let e := PreservesProduct.iso G F ≪≫ Types.Small.productIso fun j ↦ G.obj (F j)
  have he (i : ι) : G.map (Pi.π F i) =
      e.hom ≫ ↾fun s ↦ (equivShrink (∀ j, G.obj (F j))).symm s i := by
    simp [e,piComparison_comp_π]
  have hEq : (fun s : Γ(∏ᶜ F,U) => fun i => (Pi.π F i).app U s) =
      fun s => (equivShrink (∀ j, G.obj (F j))).symm (e.hom s) := by
    funext s i
    change G.map (Pi.π F i) s = _
    rw [he i,types_comp]
    rfl
  rw [hEq]
  exact (equivShrink _).symm.bijective.comp ((isIso_iff_bijective e.hom).mp inferInstance)
end
end BiranII.NativeModuleProductSections
