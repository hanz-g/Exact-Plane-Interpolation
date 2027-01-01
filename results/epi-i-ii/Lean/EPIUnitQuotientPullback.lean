import EPIUnitQuotientStalk
import EPIExtensionTwist

/-! Pullback of an extension of the unit by an arbitrary module. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.SheafOfModules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} {A : X.Modules}

theorem pull_mono (D : ExtRow A (line X)) (g : Y ⟶ X) :
    Mono ((pullback g).map D.i) := by
  let φ := g.toRingCatSheafHom
  change Mono ((SheafOfModules.pullback φ).map D.i)
  rw [SheafOfModules.mono_iff_forall_injective_stalkMapCommRing]
  intro y
  let _ := stalkAlgebra φ y
  let f := PresheafOfModules.stalkMapCommRing (S := X.sheaf.obj) (g y) D.i.val
  have hb : Function.Injective (LinearMap.baseChange ↑(TopCat.Presheaf.stalk Y.sheaf.obj y) f) :=
    injective_extend ↑(TopCat.Presheaf.stalk Y.sheaf.obj y) f (split_stalk D (g y))
  have he : ⇑(PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) y
      ((SheafOfModules.pullback φ).map D.i).val) =
      ⇑(pullbackStalkEquiv φ D.E y) ∘
        ⇑(LinearMap.baseChange ↑(TopCat.Presheaf.stalk Y.sheaf.obj y) f) ∘
        ⇑(pullbackStalkEquiv φ A y).symm := by
    funext t
    simpa only [Function.comp_apply,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] using
      (DFunLike.congr_fun (pullbackStalkEquiv_naturality φ A y D.i)
        ((pullbackStalkEquiv φ A y).symm t)).symm
  rw [he]
  exact (LinearEquiv.injective _).comp (hb.comp (LinearEquiv.injective _))

theorem pull_exact (D : ExtRow A (line X)) (g : Y ⟶ X) :
    (D.sc.map (pullback g)).ShortExact :=
  map_short_of_mono D (pullback g) (pull_mono D g)

end
end EPI.ExtRow
