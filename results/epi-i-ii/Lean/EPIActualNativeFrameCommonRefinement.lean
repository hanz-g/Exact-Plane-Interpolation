import EPIActualNativeFrameCoefficient
import EPIActualOverSiteDirectSubopenFrame
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! A transition established on one true common open restricts to any
further true cell refinement. There is no choice of coordinates or
frame and no equation of different larger opens. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualNativeFrameCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativeLaurentChartReadback
universe u
variable {X : Scheme.{u}}
private abbrev O (S : Scheme.{u}) : S.Modules := SheafOfModules.unit S.ringCatSheaf

theorem actual_over_site_frame_section_restrict (M : X.Modules)
    {T U : X.Opens} (h : T ≤ U) (e : O U.toScheme ≅ M.restrict U.ι) :
    ambientCompatibleFrameSection M T (restrictNativeFrame M (homOfLE h) e) =
      M.presheaf.map (homOfLE h).op (ambientCompatibleFrameSection M U e) :=
  (congrArg (ambientCompatibleFrameSection M T)
    (over_site_and_direct_native_subopen_frame_eq h M e)).trans
      (native_direct_subopen_frame_ambient_section M h e)

theorem actual_over_site_frame_restrict_nested (M : X.Modules)
    {T V U : X.Opens} (h₀ : T ≤ V) (h₁ : V ≤ U) (e : O U.toScheme ≅ M.restrict U.ι) :
    restrictNativeFrame M (homOfLE h₀) (restrictNativeFrame M (homOfLE h₁) e) =
      restrictNativeFrame M (homOfLE (h₀.trans h₁)) e := by
  let eV := restrictNativeFrame M (homOfLE h₁) e
  let eT := restrictNativeFrame M (homOfLE h₀) eV
  let e' := restrictNativeFrame M (homOfLE (h₀.trans h₁)) e
  let s := ambientCompatibleFrameSection M U e
  let i : T ⟶ V := homOfLE h₀
  let j : V ⟶ U := homOfLE h₁
  let k : T ⟶ U := homOfLE (h₀.trans h₁)
  have hk : i ≫ j = k := Subsingleton.elim _ _
  have hc : M.presheaf.map i.op (M.presheaf.map j.op s) = M.presheaf.map k.op s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hk]
  have ht : ambientCompatibleFrameSection M T eT = ambientCompatibleFrameSection M T e' :=
    (actual_over_site_frame_section_restrict M h₀ eV).trans
      ((congrArg (M.presheaf.map i.op).hom (actual_over_site_frame_section_restrict M h₁ e)).trans
        (hc.trans (actual_over_site_frame_section_restrict M (h₀.trans h₁) e).symm))
  apply Iso.ext
  exact (ambientCompatibleFrameSection_hom M T eT).symm.trans
    ((congrArg (frameHom M T) ht).trans (ambientCompatibleFrameSection_hom M T e'))

theorem actual_over_site_frame_scalar_restrict (M : X.Modules) {T H : X.Opens}
    (l : T ≤ H) (e₀ e₁ : O H.toScheme ≅ M.restrict H.ι) (a : Γ(H.toScheme,⊤))
    (h : e₁.hom = (O H.toScheme).globalSectionsSmul a ≫ e₀.hom) :
    (restrictNativeFrame M (homOfLE l) e₁).hom =
      (O T.toScheme).globalSectionsSmul ((X.homOfLE l).appTop a) ≫
        (restrictNativeFrame M (homOfLE l) e₀).hom := by
  let i : T ⟶ H := homOfLE l
  let F₀ := restrictNativeFrame M i e₀
  let F₁ := restrictNativeFrame M i e₁
  let r : Γ(X,H) := H.topIso.hom a
  let b : Γ(X,T) := X.presheaf.map i.op r
  let s := ambientCompatibleFrameSection M H e₀
  let t := M.presheaf.map i.op s
  have hAmbient :
      ambientCompatibleFrameSection M H e₁ = r • s := by
    let j : H ⟶ H := homOfLE le_rfl
    have hj : j = 𝟙 H := Subsingleton.elim _ _
    have hd (e : O H.toScheme ≅ M.restrict H.ι) :
        M.presheaf.map j.op (ambientCompatibleFrameSection M H e) =
          ambientCompatibleFrameSection M H e := by
      rw [hj]
      exact ConcreteCategory.congr_hom (M.presheaf.map_id (op H)) _
    have idF (e : O H.toScheme ≅ M.restrict H.ι) :
        (nativeDirectSubopenFrame (le_rfl : H ≤ H) M e).hom = e.hom :=
      (ambientCompatibleFrameSection_hom M H (nativeDirectSubopenFrame le_rfl M e)).symm.trans
        ((congrArg (frameHom M H)
          ((native_direct_subopen_frame_ambient_section M le_rfl e).trans (hd e))).trans
            (ambientCompatibleFrameSection_hom M H e))
    have hd' :
        (nativeDirectSubopenFrame (le_rfl : H ≤ H) M e₁).hom =
          (O H.toScheme).globalSectionsSmul a ≫ (nativeDirectSubopenFrame (le_rfl : H ≤ H) M e₀).hom :=
      (idF e₁).trans (h.trans (congrArg ((O H.toScheme).globalSectionsSmul a ≫ ·) (idF e₀).symm))
    exact (hd e₁).symm.trans
      ((native_direct_subopen_frame_transition_as_ambient_sections M le_rfl le_rfl e₀ e₁ a hd').trans
        (congrArg (r • ·) (hd e₀)))
  have hv : ambientCompatibleFrameSection M T F₁ = b • t :=
    (actual_over_site_frame_section_restrict M l e₁).trans
      ((congrArg (M.presheaf.map i.op).hom hAmbient).trans (M.map_smul i r s))
  have ht : ambientCompatibleFrameSection M T F₀ = t := actual_over_site_frame_section_restrict M l e₀
  have ha : T.topIso.inv b = (X.homOfLE l).appTop a :=
    (Scheme.homOfLE_appTop_topIso_inv l r).symm.trans
      (congrArg (X.homOfLE l).appTop (H.topIso.hom_inv_id_apply a))
  have hF : frameHom M T t = F₀.hom :=
    (congrArg (frameHom M T) ht.symm).trans (ambientCompatibleFrameSection_hom M T F₀)
  exact (ambientCompatibleFrameSection_hom M T F₁).symm.trans
    ((congrArg (frameHom M T) hv).trans ((frameHom_scalar_coefficient M T t b).trans
      ((congrArg (fun z : Γ(T.toScheme,⊤) => (O T.toScheme).globalSectionsSmul z ≫ frameHom M T t) ha).trans
        (congrArg ((O T.toScheme).globalSectionsSmul ((X.homOfLE l).appTop a) ≫ ·) hF))))

theorem actual_over_site_frame_scalar_on_common_refinement (M : X.Modules)
    {T H C₀ C₁ P₀ P₁ : X.Opens}
    (h₀ : H ≤ P₀) (h₁ : H ≤ P₁) (c₀ : C₀ ≤ P₀) (c₁ : C₁ ≤ P₁)
    (t₀ : T ≤ C₀) (t₁ : T ≤ C₁) (l : T ≤ H)
    (e₀ : O P₀.toScheme ≅ M.restrict P₀.ι)
    (e₁ : O P₁.toScheme ≅ M.restrict P₁.ι) (a : Γ(H.toScheme,⊤))
    (h : (restrictNativeFrame M (homOfLE h₁) e₁).hom =
      (O H.toScheme).globalSectionsSmul a ≫ (restrictNativeFrame M (homOfLE h₀) e₀).hom) :
    (restrictNativeFrame M (homOfLE t₁) (restrictNativeFrame M (homOfLE c₁) e₁)).hom =
      (O T.toScheme).globalSectionsSmul ((X.homOfLE l).appTop a) ≫
        (restrictNativeFrame M (homOfLE t₀) (restrictNativeFrame M (homOfLE c₀) e₀)).hom := by
  have h0 := (actual_over_site_frame_restrict_nested M t₀ c₀ e₀).trans
    (actual_over_site_frame_restrict_nested M l h₀ e₀).symm
  have h1 := (actual_over_site_frame_restrict_nested M t₁ c₁ e₁).trans
    (actual_over_site_frame_restrict_nested M l h₁ e₁).symm
  exact (congrArg Iso.hom h1).trans
    ((actual_over_site_frame_scalar_restrict M l _ _ a h).trans
      (congrArg (fun e => (O T.toScheme).globalSectionsSmul ((X.homOfLE l).appTop a) ≫ e.hom) h0.symm))

end EPI.ActualNativeLaurentChartReadback
