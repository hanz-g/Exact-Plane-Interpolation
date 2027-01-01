import EPIActualNativeFrameCommonRefinement
import Mathlib.AlgebraicGeometry.Properties

/-! The exact scalar between two already-glued native frames is detected
on any nonempty actual smaller open of an integral scheme. This uses
only injectivity of the true structural restriction on the same chart;
no assertion of global chart coordinates or frame compatibility. -/
noncomputable section
namespace EPI.ActualNativeLaurentChartReadback
open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFramedCoefficientTransition
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}}
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf

theorem actual_native_open_top_restriction_injective [IsIntegral X]
    {S H : X.Opens} (l : S ≤ H) (hS : (S : Set X).Nonempty) :
    Function.Injective (X.homOfLE l).appTop := by
  let i : S ⟶ H := homOfLE l
  let _ : Nonempty S := hS.to_subtype
  intro r a hra
  have hv (z : Γ(H.toScheme,⊤)) :
      (X.homOfLE l).appTop z =
      S.topIso.inv (X.presheaf.map i.op (H.topIso.hom z)) :=
    (congrArg (X.homOfLE l).appTop (H.topIso.hom_inv_id_apply z).symm).trans
      (Scheme.homOfLE_appTop_topIso_inv l (H.topIso.hom z))
  have h' := (hv r).symm.trans (hra.trans (hv a))
  have h'' := (S.topIso.inv_hom_id_apply _).symm.trans
    ((congrArg S.topIso.hom h').trans (S.topIso.inv_hom_id_apply _))
  have he := AlgebraicGeometry.map_injective_of_isIntegral X i h''
  exact (H.topIso.hom_inv_id_apply r).symm.trans
    ((congrArg H.topIso.inv he).trans (H.topIso.hom_inv_id_apply a))

theorem actual_over_site_frame_scalar_detected_on_nonempty_integral_open
    [IsIntegral X] (M : X.Modules) {S H : X.Opens} (l : S ≤ H)
    (hS : (S : Set X).Nonempty) (e₀ e₁ : O H.toScheme ≅ M.restrict H.ι)
    (a : Γ(H.toScheme,⊤))
    (h : (restrictNativeFrame M (homOfLE l) e₁).hom =
      (O S.toScheme).globalSectionsSmul ((X.homOfLE l).appTop a) ≫
        (restrictNativeFrame M (homOfLE l) e₀).hom) :
    e₁.hom = (O H.toScheme).globalSectionsSmul a ≫ e₀.hom := by
  let r : Γ(H.toScheme,⊤) := (O H.toScheme).unitHomEquivTop (e₁.hom ≫ 𝟙 (M.restrict H.ι) ≫ e₀.inv)
  have he : e₁.hom = (O H.toScheme).globalSectionsSmul r ≫ e₀.hom := by
    simpa only [Category.comp_id] using
      coefficient_comp_target_frame (𝟙 (M.restrict H.ι)) e₁ e₀
  have hs := actual_over_site_frame_scalar_restrict M l e₀ e₁ r he
  let E₀ : O S.toScheme ≅ M.restrict S.ι := restrictNativeFrame M (homOfLE l) e₀
  let sr : O S.toScheme ⟶ O S.toScheme := (O S.toScheme).globalSectionsSmul ((X.homOfLE l).appTop r)
  let sa : O S.toScheme ⟶ O S.toScheme := (O S.toScheme).globalSectionsSmul ((X.homOfLE l).appTop a)
  have hc : sr≫E₀.hom=sa≫E₀.hom := hs.symm.trans h
  have cancelIso (b : O S.toScheme ⟶ O S.toScheme) : (b≫E₀.hom)≫E₀.inv=b :=
    (Category.assoc b E₀.hom E₀.inv).trans
      ((congrArg (fun g : O S.toScheme ⟶ O S.toScheme => b≫g) E₀.hom_inv_id).trans (Category.comp_id b))
  have hEnd : sr=sa := (cancelIso sr).symm.trans
    ((congrArg (fun g : O S.toScheme ⟶ M.restrict S.ι => g≫E₀.inv) hc).trans (cancelIso sa))
  have hEval (z : Γ(S.toScheme,⊤)) :
      ((O S.toScheme).globalSectionsSmul z).app (⊤ : S.toScheme.Opens)
        (1 : Γ(S.toScheme,⊤)) = z :=
    (globalSectionsSmul_app_top_apply (O S.toScheme) z (1 : Γ(S.toScheme,⊤))).trans (mul_one z)
  have hScalar : (X.homOfLE l).appTop r = (X.homOfLE l).appTop a :=
    (hEval _).symm.trans ((congrArg (fun m : O S.toScheme ⟶ O S.toScheme =>
      m.app (⊤ : S.toScheme.Opens) (1 : Γ(S.toScheme,⊤))) hEnd).trans (hEval _))
  have hr := actual_native_open_top_restriction_injective l hS hScalar
  exact he.trans (congrArg (fun z : Γ(H.toScheme,⊤) =>
    (O H.toScheme).globalSectionsSmul z ≫ e₀.hom) hr)

theorem actual_native_two_open_edge_scalar_from_one_nonempty_witness
    [IsIntegral X] (M : X.Modules) (U V S : X.Opens)
    (h₀ : S ≤ U) (h₁ : S ≤ V) (hS : (S : Set X).Nonempty)
    (e₀ : O U.toScheme ≅ M.restrict U.ι) (e₁ : O V.toScheme ≅ M.restrict V.ι)
    (a : Γ((U⊓V).toScheme,⊤))
    (h : (restrictNativeFrame M (homOfLE h₁) e₁).hom =
      (O S.toScheme).globalSectionsSmul ((X.homOfLE (le_inf h₀ h₁)).appTop a) ≫
        (restrictNativeFrame M (homOfLE h₀) e₀).hom) :
    (restrictNativeFrame M (homOfLE (inf_le_right : U⊓V≤V)) e₁).hom =
      (O (U⊓V).toScheme).globalSectionsSmul a ≫
        (restrictNativeFrame M (homOfLE (inf_le_left : U⊓V≤U)) e₀).hom := by
  let l : S ≤ U⊓V := le_inf h₀ h₁
  let E₀ := restrictNativeFrame M (homOfLE (inf_le_left : U⊓V≤U)) e₀
  let E₁ := restrictNativeFrame M (homOfLE (inf_le_right : U⊓V≤V)) e₁
  have hL := actual_over_site_frame_restrict_nested M l inf_le_left e₀
  have hR := actual_over_site_frame_restrict_nested M l inf_le_right e₁
  exact actual_over_site_frame_scalar_detected_on_nonempty_integral_open M l hS E₀ E₁ a
    ((congrArg Iso.hom hR).trans (h.trans
      (congrArg (fun e => (O S.toScheme).globalSectionsSmul ((X.homOfLE l).appTop a)≫e.hom)
        hL.symm)))

end EPI.ActualNativeLaurentChartReadback
