import EPIActualNativeFrameCoefficient
import EPIActualOverSiteDirectSubopenFrame
import TauCeti.AlgebraicGeometry.Scheme.Opens
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! A frame scalar on an original edge may be read on a genuine
subcover of that edge. Nothing requires one affine chart to contain
the whole edge. The scalar being checked is the actual native top
coefficient, with its actual restriction maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame EPI.ActualNativeFrameCoefficient
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPI.ActualNativeLaurentChartReadback
universe u v
variable {X : Scheme.{u}}
private abbrev O (S : Scheme.{u}) : S.Modules := SheafOfModules.unit S.ringCatSheaf

theorem actual_over_site_frame_scalar_detected_by_cover (M : X.Modules)
    (T : X.Opens) (e₀ e₁ : O T.toScheme ≅ M.restrict T.ι) (a : Γ(T.toScheme,⊤))
    {ι : Type v} (V : ι → X.Opens) (hV : ∀ i, V i ≤ T) (cov : T ≤ ⨆ i, V i)
    (h : ∀ i, (restrictNativeFrame M (homOfLE (hV i)) e₁).hom =
      (O (V i).toScheme).globalSectionsSmul ((X.homOfLE (hV i)).appTop a) ≫
        (restrictNativeFrame M (homOfLE (hV i)) e₀).hom) :
    e₁.hom = (O T.toScheme).globalSectionsSmul a ≫ e₀.hom := by
  let r : Γ(X,T) := T.topIso.hom a
  let s₀ := ambientCompatibleFrameSection M T e₀
  let s₁ := ambientCompatibleFrameSection M T e₁
  let j (i : ι) : V i ⟶ T := homOfLE (hV i)
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf,M.isSheaf⟩
  have hLocal (i : ι) :
      M.presheaf.map (j i).op s₁ = M.presheaf.map (j i).op (r • s₀) := by
    let b := (X.homOfLE (hV i)).appTop a
    have rd (e : O T.toScheme ≅ M.restrict T.ι) :=
      congrArg Iso.hom (over_site_and_direct_native_subopen_frame_eq (hV i) M e)
    have hv : (nativeDirectSubopenFrame (hV i) M e₁).hom =
        (O (V i).toScheme).globalSectionsSmul b ≫ (nativeDirectSubopenFrame (hV i) M e₀).hom :=
      (rd e₁).symm.trans ((h i).trans (congrArg ((O (V i).toScheme).globalSectionsSmul b ≫ ·) (rd e₀)))
    have hAmbient := native_direct_subopen_frame_transition_as_ambient_sections
      M (hV i) (hV i) e₀ e₁ b hv
    have hb : b = (V i).topIso.inv (X.presheaf.map (j i).op r) :=
      (congrArg (X.homOfLE (hV i)).appTop (T.topIso.hom_inv_id_apply a).symm).trans
        (Scheme.homOfLE_appTop_topIso_inv (hV i) r)
    have hb' : (V i).topIso.hom b = X.presheaf.map (j i).op r :=
      (congrArg (V i).topIso.hom hb).trans ((V i).topIso.inv_hom_id_apply _)
    exact hAmbient.trans
      ((congrArg (fun c : Γ(X,V i) => c • M.presheaf.map (j i).op s₀) hb').trans
        (M.map_smul (j i) r s₀).symm)
  have hs : s₁ = r • s₀ := F.eq_of_locally_eq' V T j cov s₁ (r • s₀) hLocal
  have he : e₁.hom = (O T.toScheme).globalSectionsSmul (T.topIso.inv r) ≫ e₀.hom :=
    (ambientCompatibleFrameSection_hom M T e₁).symm.trans
      ((congrArg (frameHom M T) hs).trans ((frameHom_scalar_coefficient M T s₀ r).trans
        (congrArg ((O T.toScheme).globalSectionsSmul (T.topIso.inv r) ≫ ·)
          (ambientCompatibleFrameSection_hom M T e₀))))
  exact he.trans (congrArg (fun z : Γ(T.toScheme,⊤) => (O T.toScheme).globalSectionsSmul z ≫ e₀.hom)
    (T.topIso.hom_inv_id_apply a))

end EPI.ActualNativeLaurentChartReadback
