import BiranIINativeSheafifiedRawArrowValue

/-! Equality of actual named site tensor maps is tested on every
actual raw pure section, by the genuine sheafification adjunction.
No assertion that global sections of a sheaf tensor are a raw tensor. -/
namespace BiranII.NativeSiteTensorPureExt
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualSiteTensorSection
open BiranII.NativeSheafifiedRawArrowValue
open scoped AlgebraicGeometry TensorProduct
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_site_tensor_hom_ext_pure
    {X : Scheme.{u}} (M N L : X.Modules)
    (f g : siteTensor M N ⟶ L)
    (h : ∀ (U : X.Opens) (s : Γ(M,U)) (t : Γ(N,U)),
      f.app U (pureSection M N U s t) = g.app U (pureSection M N U s t)) :
    f = g := by
  let P : NativeRaw X := MonoidalCategory.tensorObj (C := NativeRaw X) M.val N.val
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let L₀ : SheafOfModules X.ringCatSheaf := L
  let f₀ : (Sh X).obj P ⟶ L₀ := f
  let g₀ : (Sh X).obj P ⟶ L₀ := g
  have hRaw : eta P ≫ f₀.val = eta P ≫ g₀.val := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    let V : X.Opens := U.unop
    let α : Γ(M,V) ⊗[Γ(X,V)] Γ(N,V) →ₗ[Γ(X,V)] Γ(L,V) :=
      ((eta P ≫ f₀.val).app U).hom
    let β : Γ(M,V) ⊗[Γ(X,V)] Γ(N,V) →ₗ[Γ(X,V)] Γ(L,V) :=
      ((eta P ≫ g₀.val).app U).hom
    change α = β
    refine TensorProduct.ext' fun s t => ?_
    change f.app V (pureSection M N V s t) =
      g.app V (pureSection M N V s t)
    exact h V s t
  have hf : (A.homEquiv P L₀) f₀ = eta P ≫ f₀.val :=
    A.homEquiv_unit P L₀ f₀
  have hg : (A.homEquiv P L₀) g₀ = eta P ≫ g₀.val :=
    A.homEquiv_unit P L₀ g₀
  exact (A.homEquiv P L₀).injective (hf.trans (hRaw.trans hg.symm))

end
end BiranII.NativeSiteTensorPureExt
