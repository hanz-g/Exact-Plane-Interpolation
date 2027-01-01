import EPISchemeActualIdealTimesModuleRawTensor
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! Exact rank-one frame consumption for the already checked raw native
ideal product. This does not assume a presheaf monoidal or scheme tensor provider. -/
open AlgebraicGeometry CategoryTheory Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

namespace EPI.SchemeActualIdealTimesModule
universe u
noncomputable section
variable {Y : Scheme.{u}} (J : Y.IdealSheafData) (M : Y.Modules) (U : Y.Opens)

theorem productTensorToRaw_bijective_of_flat [Module.Flat Γ(Y,U) Γ(M,U)] :
    Function.Bijective (productTensorToRaw J M U) := by
  let c : Γ(J.sheaf,U) →ₗ[Γ(Y,U)] Γ(Y,U) :=
    (J.sections U).subtype.comp (J.sheafSectionsEquiv U).toLinearMap
  have hc : Function.Injective c :=
    Subtype.val_injective.comp (J.sheafSectionsEquiv U).injective
  have hTensor : Function.Injective (c.rTensor Γ(M,U)) :=
    Module.Flat.rTensor_preserves_injective_linearMap c hc
  have hAmbient : Function.Injective (productTensorToAmbient J M U) :=
    (TensorProduct.lid Γ(Y,U) Γ(M,U)).injective.comp hTensor
  refine ⟨?_, productTensorToRaw_surjective J M U⟩
  intro a b h
  apply hAmbient
  exact congrArg (fun z : (sectionProductPresheaf J M).obj (op U) => z.val) h

/-- For an actual rank-one frame of the ambient module on an open, the
actual raw map is a linear equivalence onto the very same product. -/
def productTensorToRawEquivOfFrame (s : Γ(M,U))
    (hs : Function.Bijective (fun r : Γ(Y,U) => r • s)) :
    Γ(J.sheaf,U) ⊗[Γ(Y,U)] Γ(M,U) ≃ₗ[Γ(Y,U)] (sectionProductPresheaf J M).obj (op U) := by
  let e : Γ(Y,U) ≃ₗ[Γ(Y,U)] Γ(M,U) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton Γ(Y,U) Γ(M,U) s) hs
  let _ : Module.Free Γ(Y,U) Γ(M,U) := Module.Free.of_equiv e
  exact LinearEquiv.ofBijective (productTensorToRaw J M U)
    (productTensorToRaw_bijective_of_flat J M U)

theorem productTensorToRawEquivOfFrame_tmul (s : Γ(M,U))
    (hs : Function.Bijective (fun r : Γ(Y,U) => r • s))
    (a : Γ(J.sheaf,U)) (t : Γ(M,U)) :
    (productTensorToRawEquivOfFrame J M U s hs (a ⊗ₜ[Γ(Y,U)] t)).val =
      (show Γ(Y,U) from Scheme.Modules.Hom.app (X := Y) J.sheafι U a) • t :=
  productTensorToRaw_tmul_coe J M U a t

end
end EPI.SchemeActualIdealTimesModule
