/-
Thin signed multiplication adapted from pinned TauCeti
ProjectiveSpectrum/TwistingSheaf/TensorProduct (Apache-2.0).
No line-bundle class import.
-/
import BiranIINativeSignedProjChartTensor
import EPIActualSiteTensorPureSection

namespace AlgebraicGeometry.Proj.twistingSheaf
open CategoryTheory TopologicalSpace Opposite TensorProduct
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

def nativeSignedTensorPresheafHom (m n : ℤ) :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := (Proj 𝒜).sheaf.obj)
      (twistingSheaf 𝒜 m).val (twistingSheaf 𝒜 n).val ⟶ (twistingSheaf 𝒜 (m+n)).val where
  app U := ModuleCat.MonoidalCategory.tensorLift (fun s t => mul 𝒜 U.unop m n s t)
    (fun s s' t => (mul 𝒜 U.unop m n).map_add₂ s s' t)
    (fun r s t => (mul 𝒜 U.unop m n).map_smul₂ r s t)
    (fun s t t' => (mul 𝒜 U.unop m n s).map_add t t')
    (fun r s t => (mul 𝒜 U.unop m n s).map_smul r t)
  naturality i := ModuleCat.MonoidalCategory.tensor_ext fun s t => (res_mul i.unop s t).symm

theorem actual_native_signed_tensor_presheaf_hom_app (m n : ℤ) (U : (Proj 𝒜).Opens) :
    ModuleCat.Hom.hom (R := (Proj 𝒜).sheaf.obj.obj (op U))
      ((nativeSignedTensorPresheafHom 𝒜 m n).app (op U)) =
      TensorProduct.lift (mul 𝒜 U m n) :=
  TensorProduct.ext' fun _ _ => rfl

theorem actual_native_signed_tensor_presheaf_hom_app_apply (m n : ℤ) (U : (Proj 𝒜).Opens)
    (w : Γ(twistingSheaf 𝒜 m,U) ⊗[Γ(Proj 𝒜,U)] Γ(twistingSheaf 𝒜 n,U)) :
    (nativeSignedTensorPresheafHom 𝒜 m n).app (op U) w =
      TensorProduct.lift (mul 𝒜 U m n) w :=
  congrArg (fun t => t w) (actual_native_signed_tensor_presheaf_hom_app 𝒜 m n U)

end
end AlgebraicGeometry.Proj.twistingSheaf
