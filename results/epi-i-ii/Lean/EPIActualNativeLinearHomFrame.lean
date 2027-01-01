import EPIActualNativeNamedDualTensorIso

/-! The official native linear-Hom module of two truly framed rank-one
modules is again truly framed. The generator is the actual iso between
the two restricted modules, and its restriction is the actual conjugate
by the pinned geometric open restriction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u

private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

private theorem structure_scalar_bijective (Y : Scheme.{u}) :
    Function.Bijective (fun r : Γ(Y,⊤) => (O Y).globalSectionsSmul r) := by
  let e := (O Y).unitHomEquivTop
  have h (r : Γ(Y,⊤)) : e ((O Y).globalSectionsSmul r) = r := by
    have h₁ : e ((O Y).globalSectionsSmul r) =
        ((O Y).globalSectionsSmul r).app (⊤ : Y.Opens) (1 : Γ(Y,⊤)) := rfl
    exact h₁.trans ((globalSectionsSmul_app_top_apply (O Y) r (1 : Γ(Y,⊤))).trans (mul_one r))
  have hf : (fun r : Γ(Y,⊤) => (O Y).globalSectionsSmul r) =
      (fun r : Γ(Y,⊤) => e.symm r) :=
    funext fun r => e.injective ((h r).trans (e.apply_symm_apply r).symm)
  rw [hf]
  exact e.symm.bijective

private theorem scalar_post_iso_bijective {Y : Scheme.{u}} {A B : Y.Modules}
    (g : A ≅ B) (e : O Y ≅ B) :
    Function.Bijective (fun r : Γ(Y,⊤) => g.hom ≫ B.globalSectionsSmul r) := by
  let u := (e ≪≫ g.symm).homCongr e
  have h (r : Γ(Y,⊤)) : u ((O Y).globalSectionsSmul r) = g.hom ≫ B.globalSectionsSmul r := by
    change (g.hom ≫ e.inv) ≫ (O Y).globalSectionsSmul r ≫ e.hom =
      g.hom ≫ B.globalSectionsSmul r
    have he : e.inv ≫ (O Y).globalSectionsSmul r ≫ e.hom = B.globalSectionsSmul r := by
      rw [← Category.assoc, ← globalSectionsSmul_naturality e.inv r,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.assoc _ _ _).trans (congrArg (fun t => g.hom ≫ t) he)
  have hfun : (fun r : Γ(Y,⊤) => g.hom ≫ B.globalSectionsSmul r) =
      u ∘ (fun r => (O Y).globalSectionsSmul r) := funext fun r => (h r).symm
  rw [hfun]
  exact u.bijective.comp (structure_scalar_bijective Y)

/-- One true frame for each input yields a true native frame on the
same actual open for the official local linear-Hom module. -/
def nativeLinearHomFrame {X : Scheme.{u}} (A B : X.Modules) (U : X.Opens)
    (eA : O U.toScheme ≅ A.restrict U.ι) (eB : O U.toScheme ≅ B.restrict U.ι) :
    O U.toScheme ≅ (nativeLinearHomModuleSheaf A B).restrict U.ι := by
  let H := nativeLinearHomModuleSheaf A B
  let φ := eA.symm ≪≫ eB
  let s : Γ(H,U) := φ.hom
  refine EPI.ActualOpenModuleFrame.frameIso H U s (fun V hV => ?_)
  let f : V ⟶ U := homOfLE hV
  let R := restrictFunctor (X.homOfLE (leOfHom f))
  let g := (nativeOpenRestrictComparison A f).symm ≪≫ R.mapIso φ ≪≫ nativeOpenRestrictComparison B f
  let b := restrictNativeFrame B f eB
  have hg : g.hom = nativeOpenHomRestrict A B f φ.hom := by
    simp only [g,R,nativeOpenHomRestrict,Iso.homCongr_apply,Iso.trans_hom,Iso.symm_hom,
      Functor.mapIso_hom]
  change Function.Bijective (fun r : Γ(X,V) =>
    nativeOpenHomRestrict A B f φ.hom ≫ (B.restrict V.ι).globalSectionsSmul (V.topIso.inv r))
  rw [← hg]
  exact (scalar_post_iso_bijective g b).comp (ConcreteCategory.bijective_of_isIso V.topIso.inv)

theorem nativeLinearHom_hasNativeCofinalFrames {X : Scheme.{u}} (A B : X.Modules)
    (hA : HasNativeCofinalFrames A) (hB : HasNativeCofinalFrames B) :
    HasNativeCofinalFrames (nativeLinearHomModuleSheaf A B) := by
  intro U x hx
  obtain ⟨V,hVU,hxV,⟨eA⟩⟩ := hA U x hx
  obtain ⟨W,hWV,hxW,⟨eB⟩⟩ := hB V x hxV
  exact ⟨W,hWV.trans hVU,hxW,⟨nativeLinearHomFrame A B W
    (restrictNativeFrame A (homOfLE hWV) eA) eB⟩⟩

end EPI.ActualOpenDualFrame
