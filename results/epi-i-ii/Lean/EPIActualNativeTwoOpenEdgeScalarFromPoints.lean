import EPIActualNativeFrameScalarCoverDetection
import EPIActualNativeFrameCommonRefinement

/-! Pointwise native edge scalar detection for two actual open frames.
The physical witnesses may be strictly smaller than their intersection.
This generic typed lemma keeps the original module fixed throughout. -/
noncomputable section
namespace EPI.ActualNativeLaurentChartReadback
open AlgebraicGeometry CategoryTheory TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X : Scheme.{u}} (M : X.Modules)
private abbrev O (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

theorem actual_native_two_open_edge_scalar_from_point_witnesses
    (U V : X.Opens) (e₀ : O U.toScheme ≅ M.restrict U.ι) (e₁ : O V.toScheme ≅ M.restrict V.ι)
    (a : Γ((U⊓V).toScheme,⊤))
    (h : ∀ x : X, x∈U⊓V →
      ∃ (S : X.Opens) (h₀ : S≤U) (h₁ : S≤V), x∈S ∧
        (restrictNativeFrame M (homOfLE h₁) e₁).hom =
          (O S.toScheme).globalSectionsSmul ((X.homOfLE (le_inf h₀ h₁)).appTop a) ≫
          (restrictNativeFrame M (homOfLE h₀) e₀).hom) :
    (restrictNativeFrame M (homOfLE (inf_le_right : U⊓V≤V)) e₁).hom =
      (O (U⊓V).toScheme).globalSectionsSmul a ≫
        (restrictNativeFrame M (homOfLE (inf_le_left : U⊓V≤U)) e₀).hom := by
  classical
  let T := U⊓V
  let E₀ := restrictNativeFrame M (homOfLE (inf_le_left : T≤U)) e₀
  let E₁ := restrictNativeFrame M (homOfLE (inf_le_right : T≤V)) e₁
  have hChoose (x : T) := h x.val x.property
  choose S h₀ h₁ hx hs using hChoose
  let l (x : T) : S x≤T := le_inf (h₀ x) (h₁ x)
  have hCov : T≤⨆ x : T,S x := fun y hy => Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩
  refine actual_over_site_frame_scalar_detected_by_cover M T E₀ E₁ a S l hCov fun x => ?_
  have h₀' : restrictNativeFrame M (homOfLE (l x)) E₀ =
      restrictNativeFrame M (homOfLE (h₀ x)) e₀ :=
    actual_over_site_frame_restrict_nested M (l x) inf_le_left e₀
  have h₁' : restrictNativeFrame M (homOfLE (l x)) E₁ =
      restrictNativeFrame M (homOfLE (h₁ x)) e₁ :=
    actual_over_site_frame_restrict_nested M (l x) inf_le_right e₁
  exact (congrArg Iso.hom h₁').trans ((hs x).trans
    (congrArg (fun r => (O (S x).toScheme).globalSectionsSmul ((X.homOfLE (l x)).appTop a) ≫ r)
      (congrArg Iso.hom h₀'.symm)))

end EPI.ActualNativeLaurentChartReadback
