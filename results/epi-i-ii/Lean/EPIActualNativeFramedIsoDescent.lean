import EPIActualNativeRestrictedImage

/-! A native morphism is globally an iso if, on cofinal actual opens,
its restriction is an iso and the actual target carries a frame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeRestrictedImage
open scoped AlgebraicGeometry

namespace EPI.ActualNativeAdjointFrames
universe u
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem framed_one_compare {X : Scheme.{u}} {M N : X.Modules}
    (k : M ⟶ N) (V : X.Opens) (e : O V.toScheme ≅ N.restrict V.ι)
    (hk : IsIso ((restrictFunctor V.ι).map k)) :
    ∃ a : O V.toScheme ≅ M.restrict V.ι,
      a.hom ≫ (restrictFunctor V.ι).map k =
        (O V.toScheme).globalSectionsSmul 1 ≫ e.hom := by
  let kV := (restrictFunctor V.ι).map k
  let _ : IsIso kV := hk
  let a := e ≪≫ (asIso kV).symm
  have hOne : (O V.toScheme).globalSectionsSmul 1 ≫ e.hom = e.hom :=
    (congrArg (fun b => b ≫ e.hom) (globalSectionsSmul_one (O V.toScheme))).trans
      (Category.id_comp e.hom)
  refine ⟨a, ?_⟩
  change (e.hom ≫ (asIso kV).inv) ≫ (asIso kV).hom = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun b => e.hom ≫ b) (asIso kV).inv_hom_id).trans
      ((Category.comp_id e.hom).trans hOne.symm))

theorem actual_native_isIso_of_cofinal_framed_restrictions
    {X : Scheme.{u}} {M N : X.Modules} (k : M ⟶ N)
    (h : ∀ (T : X.Opens) (x : T), ∃ (V : X.Opens) (_ : V ⟶ T),
      x.val ∈ V ∧ IsIso ((restrictFunctor V.ι).map k) ∧
        Nonempty (O V.toScheme ≅ N.restrict V.ι)) :
    IsIso k := by
  obtain ⟨e,he⟩ : ∃ e : M ≅ N, e.hom ≫ 𝟙 N = k := by
    refine native_iso_of_cofinal_framed_principal_images k (𝟙 N) ?_
    intro T x
    obtain ⟨V,j,hx,hk,⟨c⟩⟩ := h T x
    obtain ⟨a,ha⟩ := framed_one_compare k V c hk
    have hc : c.hom ≫ (restrictFunctor V.ι).map (𝟙 N) =
        (O V.toScheme).globalSectionsSmul 1 ≫ c.hom :=
      (congrArg (fun b => c.hom ≫ b) ((restrictFunctor V.ι).map_id N)).trans
        ((Category.comp_id c.hom).trans
          ((congrArg (fun b => b ≫ c.hom) (globalSectionsSmul_one (O V.toScheme))).trans
            (Category.id_comp c.hom)).symm)
    exact ⟨V,j,hx,a,c,c,1,1,isRegular_one,isRegular_one,ha,hc,rfl⟩
  have hh : e.hom = k := (Category.comp_id e.hom).symm.trans he
  exact hh ▸ (Iso.isIso_hom e)

end EPI.ActualNativeAdjointFrames
