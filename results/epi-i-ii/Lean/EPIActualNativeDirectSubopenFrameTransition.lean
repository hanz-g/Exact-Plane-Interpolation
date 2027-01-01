import EPIActualNativeDirectSubopenFrameSection

/-! A native scalar comparison on the actual smaller scheme is the
same ambient transition coefficient under the canonical top ring iso. -/
noncomputable section
namespace EPI.ActualNativeLaurentChartReadback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}}

private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

private theorem ambient_frame_scale (M : X.Modules) (U : X.Opens)
    (e₀ e₁ : O U.toScheme ≅ M.restrict U.ι) (r : Γ(U.toScheme,⊤))
    (h : e₁.hom = (O U.toScheme).globalSectionsSmul r ≫ e₀.hom) :
    ambientCompatibleFrameSection M U e₁ =
      (U.topIso.hom r) • ambientCompatibleFrameSection M U e₀ := by
  let Q := M.restrict U.ι
  let a : Γ(X,U) := U.topIso.hom r
  let s := Q.unitHomEquivTop e₁.hom
  let t := Q.unitHomEquivTop e₀.hom
  have hv : s = r • t := by
    change e₁.hom.app ⊤ (1 : Γ(U.toScheme,⊤)) =
      r • e₀.hom.app ⊤ (1 : Γ(U.toScheme,⊤))
    have hh := congrArg (fun k : O U.toScheme ⟶ Q => k.app ⊤ (1 : Γ(U.toScheme,⊤))) h
    change e₁.hom.app ⊤ (1 : Γ(U.toScheme,⊤)) =
      e₀.hom.app ⊤ (((O U.toScheme).globalSectionsSmul r).app ⊤ (1 : Γ(U.toScheme,⊤))) at hh
    have hr : ((O U.toScheme).globalSectionsSmul r).app ⊤ (1 : Γ(U.toScheme,⊤)) = r :=
      (globalSectionsSmul_app_top_apply (O U.toScheme) r (1 : Γ(U.toScheme,⊤))).trans (mul_one r)
    have hOne : r • (1 : Γ(U.toScheme,⊤)) = r := mul_one r
    have hLin : e₀.hom.app ⊤ (r • (1 : Γ(U.toScheme,⊤))) =
        r • e₀.hom.app ⊤ (1 : Γ(U.toScheme,⊤)) :=
      Scheme.Modules.Hom.app_smul (X := U.toScheme) e₀.hom r (1 : Γ(U.toScheme,⊤))
    have hR : e₀.hom.app ⊤ r = r • e₀.hom.app ⊤ (1 : Γ(U.toScheme,⊤)) :=
      (congrArg (fun x : Γ(U.toScheme,⊤) => e₀.hom.app ⊤ x) hOne.symm).trans hLin
    exact hh.trans ((congrArg (e₀.hom.app ⊤).hom hr).trans hR)
  let _ : Module Γ(X,U) Γ(Q,⊤) := Module.compHom _ U.topIso.inv.hom
  let E := nativeOpenTopLinearEquiv M U
  have hLin := E.map_smul a t
  change E (U.topIso.inv (U.topIso.hom r) • t) = a • E t at hLin
  rw [U.topIso.hom_inv_id_apply] at hLin
  exact (congrArg (fun z : Γ(Q,⊤) => E z) hv).trans hLin

theorem native_direct_subopen_frame_transition_as_ambient_sections (M : X.Modules)
    {U V₀ V₁ : X.Opens} (h₀ : U ≤ V₀) (h₁ : U ≤ V₁)
    (e₀ : O V₀.toScheme ≅ M.restrict V₀.ι) (e₁ : O V₁.toScheme ≅ M.restrict V₁.ι)
    (r : Γ(U.toScheme,⊤))
    (h : (nativeDirectSubopenFrame h₁ M e₁).hom =
      (O U.toScheme).globalSectionsSmul r ≫ (nativeDirectSubopenFrame h₀ M e₀).hom) :
    M.presheaf.map (homOfLE h₁).op (ambientCompatibleFrameSection M V₁ e₁) =
      U.topIso.hom r • M.presheaf.map (homOfLE h₀).op (ambientCompatibleFrameSection M V₀ e₀) :=
  (native_direct_subopen_frame_ambient_section M h₁ e₁).symm.trans
    ((ambient_frame_scale M U (nativeDirectSubopenFrame h₀ M e₀)
      (nativeDirectSubopenFrame h₁ M e₁) r h).trans
      (congrArg (U.topIso.hom r • ·) (native_direct_subopen_frame_ambient_section M h₀ e₀)))

end EPI.ActualNativeLaurentChartReadback
