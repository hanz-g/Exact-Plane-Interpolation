import EPIActualSiteLinearHomModuleSheaf

/-! The genuine native morphism space is the top section module of
the existing native local linear-Hom. This comparison reads each
restriction back as the actual Scheme restriction functor. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u w

private def opensTopSectionEquiv {X : Scheme.{u}} (F : X.Opensᵒᵖ ⥤ Type w) :
    F.sections ≃ F.obj (op (⊤ : X.Opens)) where
  toFun s := s.val (op ⊤)
  invFun s := ⟨fun U => F.map U.unop.leTop.op s,by
    intro U V f
    have h : U.unop.leTop.op ≫ f = V.unop.leTop.op := Subsingleton.elim _ _
    rw [← Functor.map_comp_apply,h]⟩
  left_inv s := Subtype.ext (funext fun U => s.property U.unop.leTop.op)
  right_inv s := by
    change F.map (⊤ : X.Opens).leTop.op s = s
    have h : (⊤ : X.Opens).leTop.op = 𝟙 (op (⊤ : X.Opens)) := Subsingleton.elim _ _
    rw [h]
    exact ConcreteCategory.congr_hom (F.map_id _) s

/-- This uses the actual site module, not a substituted tensor or
an unrelated isomorphic carrier. -/
def nativeGlobalLinearHomSectionsEquiv {X : Scheme.{u}} (A B : X.Modules) :
    (A ⟶ B) ≃ Γ(nativeLinearHomModuleSheaf A B,⊤) :=
  (SheafOfModules.linearHomSectionsEquiv A B).symm.trans
    ((opensTopSectionEquiv (A.val.linearHom B).obj).trans (siteLinearHomNativeOpenEquiv A B ⊤))

/-- Actual restriction of the compatible section of Hom recovers the
literal morphism obtained by the actual smaller open restriction. -/
theorem nativeGlobalLinearHomSectionsEquiv_restrict {X : Scheme.{u}}
    (A B : X.Modules) (φ : A ⟶ B) (V : X.Opens) :
    nativeLinearHomModuleSectionsEquiv A B V
      ((nativeLinearHomModuleSheaf A B).presheaf.map V.leTop.op
        (nativeGlobalLinearHomSectionsEquiv A B φ)) =
      (restrictFunctor V.ι).map φ := by
  let s := (SheafOfModules.linearHomSectionsEquiv A B).symm φ
  change nativeOpenHomRestrict A B V.leTop
      (siteLinearHomNativeOpenEquiv A B ⊤ (s.val (op ⊤))) = (restrictFunctor V.ι).map φ
  rw [← siteLinearHomNativeOpenEquiv_restrict, s.property V.leTop.op]
  change siteLinearHomNativeOpenEquiv A B V
    (((SheafOfModules.linearHomSectionsEquiv A B).symm φ).val (op V)) =
    (restrictFunctor V.ι).map φ
  have hS :
      (((SheafOfModules.linearHomSectionsEquiv A B).symm φ).val (op V)) =
        ((SheafOfModules.linearHomObjEquiv A B V).symm (φ.over V)) :=
    SheafOfModules.linearHomSectionsEquiv_symm_apply A B φ (op V)
  refine (congrArg (siteLinearHomNativeOpenEquiv A B V) hS).trans ?_
  let d := Scheme.Modules.overEquiv V
  let a := (Scheme.Modules.overFunctorEquiv V).app A
  let b := (Scheme.Modules.overFunctorEquiv V).app B
  have h : d.functor.map (φ.over V) ≫ b.hom = a.hom ≫ (restrictFunctor V.ι).map φ :=
    (Scheme.Modules.overFunctorEquiv V).hom.naturality φ
  have hE := (SheafOfModules.linearHomObjEquiv A B V).apply_symm_apply (φ.over V)
  change a.inv ≫ d.functor.map
    ((SheafOfModules.linearHomObjEquiv A B V)
      ((SheafOfModules.linearHomObjEquiv A B V).symm (φ.over V))) ≫ b.hom =
      (restrictFunctor V.ι).map φ
  exact (congrArg (fun t : A.over V ⟶ B.over V => a.inv ≫ d.functor.map t ≫ b.hom) hE).trans
    ((congrArg (fun t => a.inv ≫ t) h).trans (a.inv_hom_id_assoc _))

end EPI.ActualOpenDualFrame
