import EPIActualOpenModuleCompatibleBasis
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Native frame sections are natural under an actual module morphism
and use the same ambient/open scalar dictionary. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenModuleFrame EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry

namespace EPI.ActualNativeFrameCoefficient
universe u
variable {X : Scheme.{u}}

private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

private theorem frameHom_value (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    nativeOpenTopLinearEquiv M U ((M.restrict U.ι).unitHomEquivTop (frameHom M U s)) = s := by
  have he : (M.restrict U.ι).unitHomEquivTop (frameHom M U s) =
      restrictedBasisSection M U s :=
    Equiv.apply_symm_apply _ _
  rw [he]
  let i : U ⟶ U.ι ''ᵁ (⊤ : U.toScheme.Opens) := eqToHom U.ι_image_top.symm
  let j : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U := homOfLE (U.ι_image_le ⊤)
  change M.presheaf.map i.op (M.presheaf.map j.op s) = s
  have h : i ≫ j = 𝟙 U := Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,h]
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) s

private theorem nativeOpenTopLinearEquiv_natural {A B : X.Modules} (m : A ⟶ B) (U : X.Opens)
    (v : Γ(A.restrict U.ι,⊤)) :
    nativeOpenTopLinearEquiv B U
        (Scheme.Modules.Hom.app (X := U.toScheme) ((restrictFunctor U.ι).map m) ⊤ v) =
      Scheme.Modules.Hom.app (X := X) m U (nativeOpenTopLinearEquiv A U v) := by
  let W := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let k : U ⟶ W := eqToHom U.ι_image_top.symm
  let w : Γ(A,W) := (A.restrictAppIso U.ι ⊤).hom v
  change B.presheaf.map k.op (m.app W w) = m.app U (A.presheaf.map k.op w)
  exact (ConcreteCategory.congr_hom (m.mapPresheaf.naturality k.op) w).symm

theorem frameHom_comp_native_restrict_map {A B : X.Modules} (m : A ⟶ B) (U : X.Opens)
    (s : Γ(A,U)) :
    frameHom A U s ≫ (restrictFunctor U.ι).map m = frameHom B U (m.app U s) := by
  apply (B.restrict U.ι).unitHomEquivTop.injective
  apply (nativeOpenTopLinearEquiv B U).injective
  let t := (A.restrict U.ι).unitHomEquivTop (frameHom A U s)
  have hComp : (B.restrict U.ι).unitHomEquivTop
      (frameHom A U s ≫ (restrictFunctor U.ι).map m) =
      Scheme.Modules.Hom.app (X := U.toScheme) ((restrictFunctor U.ι).map m) ⊤ t := rfl
  exact (congrArg (nativeOpenTopLinearEquiv B U) hComp).trans
    ((nativeOpenTopLinearEquiv_natural m U t).trans
      ((congrArg (m.app U).hom (frameHom_value A U s)).trans
        (frameHom_value B U (m.app U s)).symm))

theorem frameHom_scalar_coefficient (A : X.Modules) (U : X.Opens) (s : Γ(A,U))
    (a : Γ(X,U)) :
    frameHom A U (a • s) =
      (O U.toScheme).globalSectionsSmul (U.topIso.inv a) ≫ frameHom A U s := by
  let D := A.restrict U.ι
  let _ : Module Γ(X,U) Γ(D,⊤) := Module.compHom _ U.topIso.inv.hom
  let E := nativeOpenTopLinearEquiv A U
  let b : Γ(U.toScheme,⊤) := U.topIso.inv a
  let t := D.unitHomEquivTop (frameHom A U s)
  apply D.unitHomEquivTop.injective
  apply E.injective
  have h₁ : (D.unitHomEquivTop
      ((O U.toScheme).globalSectionsSmul b ≫ frameHom A U s)) =
      Scheme.Modules.Hom.app (X := U.toScheme) (frameHom A U s) ⊤
        (((O U.toScheme).globalSectionsSmul b).app ⊤ (1 : Γ(U.toScheme,⊤))) := rfl
  have h₂ : ((O U.toScheme).globalSectionsSmul b).app ⊤ (1 : Γ(U.toScheme,⊤)) = b :=
    (globalSectionsSmul_app_top_apply (O U.toScheme) b (1 : Γ(U.toScheme,⊤))).trans (mul_one b)
  have h₃ : Scheme.Modules.Hom.app (X := U.toScheme) (frameHom A U s) ⊤ b = b • t := by
    let z : Γ(O U.toScheme,⊤) := (1 : Γ(U.toScheme,⊤))
    let eval := Scheme.Modules.Hom.app (X := U.toScheme) (frameHom A U s) ⊤
    have hb : b • z = (show Γ(O U.toScheme,⊤) from b) := mul_one b
    have ht : eval z = t := rfl
    exact (congrArg eval.hom hb).symm.trans
      ((Scheme.Modules.Hom.app_smul (X := U.toScheme) (frameHom A U s) b z).trans
        (congrArg (b • ·) ht))
  have h₄ : E (b • t) = a • E t := E.map_smul a t
  exact (frameHom_value A U (a • s)).trans
    (((congrArg E h₁).trans ((congrArg
      (fun r : Γ(U.toScheme,⊤) => E (Scheme.Modules.Hom.app (X := U.toScheme)
        (frameHom A U s) ⊤ r)) h₂).trans
        ((congrArg E h₃).trans (h₄.trans (congrArg (a • ·) (frameHom_value A U s)))))).symm)

end EPI.ActualNativeFrameCoefficient
