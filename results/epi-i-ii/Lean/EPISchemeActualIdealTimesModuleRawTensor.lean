import EPISchemeActualIdealTimesModule
import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! The actual ideal-times-module presheaf is the *range* of the genuine
coefficient inclusion tensored with the identity, before sheafification.
No local frame hypothesis is needed for this range statement. -/
open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

namespace EPI.SchemeActualIdealTimesModule

universe u
noncomputable section
variable {Y : Scheme.{u}} (J : Y.IdealSheafData) (M : Y.Modules) (U : Y.Opens)

def productTensorToAmbient :
    Γ(J.sheaf, U) ⊗[Γ(Y, U)] Γ(M, U) →ₗ[Γ(Y, U)] Γ(M, U) :=
  (TensorProduct.lid Γ(Y, U) Γ(M, U)).toLinearMap.comp
    (LinearMap.rTensor Γ(M, U) ((J.sections U).subtype.comp
      (J.sheafSectionsEquiv U).toLinearMap))

theorem productTensorToAmbient_tmul (a : Γ(J.sheaf, U)) (t : Γ(M, U)) :
    productTensorToAmbient J M U (a ⊗ₜ[Γ(Y, U)] t) =
      (show Γ(Y, U) from Scheme.Modules.Hom.app (X := Y) J.sheafι U a) • t :=
  (TensorProduct.lid_tmul t (J.sheafSectionsEquiv U a : Γ(Y, U))).trans
    (congrArg (fun r : Γ(Y, U) => r • t) (J.coe_sheafSectionsEquiv_apply U a))

theorem productTensorToAmbient_range :
    LinearMap.range (productTensorToAmbient J M U) = (sectionProductPresheaf J M).obj (op U) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul a t =>
      rw [productTensorToAmbient_tmul]
      let c : Γ(Y, U) := Scheme.Modules.Hom.app (X := Y) J.sheafι U a
      have hc : c • t ∈ Submodule.span Γ(Y, U) (productGenerators J M U) :=
        Submodule.subset_span ⟨c, J.sheafι_app_mem U a, t, rfl⟩
      exact hc
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · change Submodule.span Γ(Y, U) (productGenerators J M U) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, t, rfl⟩
    refine ⟨J.sectionMk a ha ⊗ₜ[Γ(Y, U)] t, ?_⟩
    exact (productTensorToAmbient_tmul J M U (J.sectionMk a ha) t).trans
      (congrArg (fun r : Γ(Y, U) => r • t) (J.sheafι_app_sectionMk a ha))

def productTensorToRaw :
    Γ(J.sheaf, U) ⊗[Γ(Y, U)] Γ(M, U) →ₗ[Γ(Y, U)]
      (sectionProductPresheaf J M).obj (op U) :=
  (productTensorToAmbient J M U).codRestrict _
    (fun z => (productTensorToAmbient_range J M U).le ⟨z, rfl⟩)

theorem productTensorToRaw_surjective : Function.Surjective (productTensorToRaw J M U) := by
  intro w
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp
    ((productTensorToAmbient_range J M U).ge w.property)
  exact ⟨z, Subtype.ext hz⟩

theorem productTensorToRaw_tmul_coe (a : Γ(J.sheaf, U)) (t : Γ(M, U)) :
    (productTensorToRaw J M U (a ⊗ₜ[Γ(Y, U)] t)).val =
      (show Γ(Y, U) from Scheme.Modules.Hom.app (X := Y) J.sheafι U a) • t :=
  productTensorToAmbient_tmul J M U a t

end
end EPI.SchemeActualIdealTimesModule
