import EPISchemeActualIdealTimesModuleRawTensor
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-! The actual product is the natural presheaf tensor image, and the
canonical map to the actual sheafified product is locally surjective
on the original site. -/
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct

namespace EPI.SchemeActualIdealTimesModule
universe u
noncomputable section
variable {Y : Scheme.{u}} (J : Y.IdealSheafData) (M : Y.Modules)

private abbrev PMod (X : Scheme.{u}) := PresheafOfModulesOfCommRing.{u} X.sheaf.obj

private abbrev asPresheaf (F : Y.Modules) : PMod Y := F.val

/-- The actual ideal inclusion tensored with the identity and followed by the left unitor. -/
def tensorPresheafAmbient :
    asPresheaf J.sheaf ⊗ asPresheaf M ⟶ asPresheaf M :=
  let i : asPresheaf J.sheaf ⟶ 𝟙_ (PMod Y) := J.sheafι.val
  (i ▷ asPresheaf M) ≫ (λ_ (asPresheaf M)).hom

theorem tensorPresheafAmbient_app_hom (U : Y.Opens) :
    ((tensorPresheafAmbient J M).app (op U)).hom =
      productTensorToAmbient J M U := by
  let p : Γ(J.sheaf,U) ⊗[Γ(Y,U)] Γ(M,U) →ₗ[Γ(Y,U)] Γ(M,U) :=
    ((tensorPresheafAmbient J M).app (op U)).hom
  change p = productTensorToAmbient J M U
  apply TensorProduct.ext'
  intro a t
  have hp : p (a ⊗ₜ[Γ(Y,U)] t) =
      (show Γ(Y,U) from Scheme.Modules.Hom.app (X := Y) J.sheafι U a) • t :=
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply
      (show Γ(Y,U) from Scheme.Modules.Hom.app (X := Y) J.sheafι U a) t
  exact hp.trans (productTensorToAmbient_tmul J M U a t).symm

private theorem tensorPresheafAmbient_mem_sheafified
    (U : Y.Opens) (z : (asPresheaf J.sheaf ⊗ asPresheaf M).obj (op U)) :
    (tensorPresheafAmbient J M).app (op U) z ∈
      (idealTimesModule J M).toSubmodule.obj (op U) := by
  apply (sectionProductPresheaf J M).le_sheafify (op U)
  rw [← productTensorToAmbient_range]
  exact ⟨z,(LinearMap.congr_fun (tensorPresheafAmbient_app_hom J M U) z).symm⟩

/-- The exact factor inside M, not an independently defined associated submodule. -/
def tensorPresheafToActualProduct :
    asPresheaf J.sheaf ⊗ asPresheaf M ⟶ asPresheaf (idealTimesModule J M).toSheafOfModules :=
  (idealTimesModule J M).toSubmodule.lift (tensorPresheafAmbient J M)
    (fun U z => tensorPresheafAmbient_mem_sheafified J M U.unop z)

theorem tensorPresheafToActualProduct_inclusion :
    tensorPresheafToActualProduct J M ≫ (inclusion J M).val = tensorPresheafAmbient J M :=
  (idealTimesModule J M).toSubmodule.lift_ι _ _

theorem tensorPresheafToActualProduct_locally_lifts
    (U : Y.Opens) (v : Γ((idealTimesModule J M).toSheafOfModules, U)) :
    ∃ S ∈ (Opens.grothendieckTopology Y) U,
      ∀ ⦃V : Y.Opens⦄ (f : V ⟶ U), S f →
      ∃ z : Γ(J.sheaf, V) ⊗[Γ(Y, V)] Γ(M, V),
        (tensorPresheafToActualProduct J M).app (op V) z =
          (Scheme.Modules.presheaf
            (show Y.Modules from (idealTimesModule J M).toSheafOfModules)).map f.op v := by
  let N := sectionProductPresheaf J M
  let x : Γ(M, U) := v.val
  have hx : x ∈ N.sheafify.toSubmodule.obj (op U) := v.property
  obtain ⟨S,hS,hLoc⟩ := N.mem_sheafify_iff.mp hx
  refine ⟨S,hS,?_⟩
  intro V f hf
  obtain ⟨z,hz⟩ := productTensorToRaw_surjective J M V
    ⟨M.presheaf.map f.op x, hLoc f hf⟩
  refine ⟨z,Subtype.ext ?_⟩
  change (tensorPresheafAmbient J M).app (op V) z = M.presheaf.map f.op x
  exact (LinearMap.congr_fun (tensorPresheafAmbient_app_hom J M V) z).trans
    (congrArg (fun w : (sectionProductPresheaf J M).obj (op V) => w.val) hz)

end
end EPI.SchemeActualIdealTimesModule
