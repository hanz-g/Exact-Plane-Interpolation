import EPIActualSiteLinearHomNativeApp
import EPIActualSiteUnitSectionHom
import EPIActualOpenNativeDualTensorEvaluation

/-! The native unit-morphism equivalence and the actual site construction
send a section to the same morphism, proved by evaluating at 1 on the
actual open scheme. Thus the native equivalence commutes with restriction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace EPI.ActualOpenDualFrame
universe u
variable {X : Scheme.{u}} (B : X.Modules)

private abbrev O : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem nativeOpen_unitFrame_value (U : X.Opens) :
    let W : U.toScheme.Opens := ⊤
    let w := Scheme.Modules.Hom.app (X := U.toScheme) (restrictUnitIso U.ι).inv W
      (1 : Γ(U.toScheme,W))
    ((O (X := X)).restrictAppIso U.ι W).hom w = (1 : Γ(X,U.ι ''ᵁ W)) := by
  change (U.ι.appIso ⊤).inv (1 : Γ(U.toScheme,⊤)) = _
  exact (U.ι.appIso ⊤).inv.hom.map_one

/-- Both canonical constructions produce the same native morphism from
the actual restricted structure module. -/
theorem nativeOpenUnitSectionLinearEquiv_eq_site (U : X.Opens) (b : Γ(B,U)) :
    nativeOpenUnitSectionLinearEquiv B U b =
      siteLinearHomNativeOpenEquiv (O (X := X)) B U
        ((SheafOfModules.linearHomObjEquiv (O (X := X)) B U).symm
          (siteUnitSectionHom B b)) := by
  let W : U.toScheme.Opens := ⊤
  let g : U.ι ''ᵁ W ⟶ U := homOfLE (U.ι_image_le W)
  let h : U ⟶ U.ι ''ᵁ W := eqToHom U.ι_image_top.symm
  let s := (SheafOfModules.linearHomObjEquiv (O (X := X)) B U).symm
    (siteUnitSectionHom B b)
  let φ := siteLinearHomNativeOpenEquiv (O (X := X)) B U s
  let w : Γ((O (X := X)).restrict U.ι,W) :=
    Scheme.Modules.Hom.app (X := U.toScheme) (restrictUnitIso U.ι).inv W (1 : Γ(U.toScheme,W))
  let v : Γ(B.restrict U.ι,W) := Scheme.Modules.Hom.app (X := U.toScheme) φ W w
  let m := B.restrictAppIso U.ι W
  have hs : SheafOfModules.linearHomObjEquiv (O (X := X)) B U s = siteUnitSectionHom B b :=
    (SheafOfModules.linearHomObjEquiv (O (X := X)) B U).apply_symm_apply _
  have hw : ((O (X := X)).restrictAppIso U.ι W).hom w = (1 : Γ(X,U.ι ''ᵁ W)) :=
    nativeOpen_unitFrame_value U
  let z : Γ(B,U.ι ''ᵁ W) := B.presheaf.map g.op b
  let C := op (Over.mk g)
  let w₀ : Γ(X,U.ι ''ᵁ W) := ((O (X := X)).restrictAppIso U.ι W).hom w
  let F := SheafOfModules.linearHomObjEquiv (O (X := X)) B U s
  have hp : m.hom v = F.val.app C w₀ :=
    siteLinearHomNativeOpenEquiv_app _ B U s W w
  have hCell : F.val.app C w₀ =
      (siteUnitSectionHom B b).val.app C (1 : Γ(X,U.ι ''ᵁ W)) := by
    change (SheafOfModules.linearHomObjEquiv (O (X := X)) B U s).val.app C
        (((O (X := X)).restrictAppIso U.ι W).hom w) =
      (siteUnitSectionHom B b).val.app C (1 : Γ(X,U.ι ''ᵁ W))
    rw [hs, hw]
  have hUnit : (siteUnitSectionHom B b).val.app C (1 : Γ(X,U.ι ''ᵁ W)) =
      (1 : Γ(X,U.ι ''ᵁ W)) • z :=
    siteUnitSectionHom_app B b (Over.mk g) _
  have hOne : (1 : Γ(X,U.ι ''ᵁ W)) • z = z := one_smul _ z
  have hv : m.hom v = B.presheaf.map g.op b := hp.trans (hCell.trans (hUnit.trans hOne))
  have hh : h ≫ g = 𝟙 U := Subsingleton.elim _ _
  have hcancel : B.presheaf.map h.op (B.presheaf.map g.op b) = b := by
    rw [← Functor.map_comp_apply, ← op_comp, hh, op_id]
    exact ConcreteCategory.congr_hom (B.presheaf.map_id (op U)) b
  let E := nativeOpenUnitSectionLinearEquiv B U
  have hc : b = E.symm φ := by
    change b = nativeOpenTopLinearEquiv B U
      (localHomEquiv U (O (X := X)) (restrictUnitIso U.ι).symm (B.restrict U.ι) φ)
    rw [localHomEquiv_apply]
    change b = B.presheaf.map h.op (m.hom v)
    exact hcancel.symm.trans (congrArg (fun z => B.presheaf.map h.op z) hv.symm)
  exact (congrArg E hc).trans (E.apply_symm_apply φ)

/-- The existing true native linear equivalence carries the actual
section restriction to the actual smaller-open morphism restriction. -/
theorem nativeOpenUnitSectionLinearEquiv_restrict {U V : X.Opens} (f : V ⟶ U) (b : Γ(B,U)) :
    nativeOpenHomRestrict (O (X := X)) B f (nativeOpenUnitSectionLinearEquiv B U b) =
      nativeOpenUnitSectionLinearEquiv B V (B.presheaf.map f.op b) := by
  simp only [nativeOpenUnitSectionLinearEquiv_eq_site]
  rw [← siteLinearHomNativeOpenEquiv_restrict]
  apply congrArg (siteLinearHomNativeOpenEquiv (O (X := X)) B V)
  apply (SheafOfModules.linearHomObjEquiv (O (X := X)) B V).injective
  rw [siteLinearHomObjEquiv_restrict, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact siteUnitSectionHom_restrict B f b

end EPI.ActualOpenDualFrame
