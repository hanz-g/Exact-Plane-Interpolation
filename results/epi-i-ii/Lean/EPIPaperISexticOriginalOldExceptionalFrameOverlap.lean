import EPIPaperISexticOriginalOldReesRatioSchemeOverlap
import EPIPaperISexticOriginalOldExceptionalRadiusRatio

/-! Restrict the original old-arm exceptional principal generators
along both actual overlap maps. The transition is the actual degree-one
Rees ratio. No claim about the second W or global line-bundle degree. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenRees
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev oldOverlapSpecTop {B : CommRingCat.{u}} {X : Scheme.{u}} (j : X ⟶ Spec B) :
    B ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso B).inv ≫ j.appTop

private theorem oldOverlapSpecTop_factor {B C : CommRingCat.{u}} {X : Scheme.{u}}
    (f : B ⟶ C) (g : X ⟶ Spec C) :
    oldOverlapSpecTop (g ≫ Spec.map f) = f ≫ oldOverlapSpecTop g := by
  change (Scheme.ΓSpecIso B).inv ≫ (g ≫ Spec.map f).appTop =
    f ≫ ((Scheme.ΓSpecIso C).inv ≫ g.appTop)
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

abbrev originalOldOverlapLeftSections (s t : OldReesOverlapIndex K) :
    CommRingCat.of (OldReesOverlapChart K s) ⟶ Γ(Spec (oldReesRatioLocalization K s t), ⊤) :=
  oldOverlapSpecTop (oldReesRatioLeft K s t)

abbrev originalOldOverlapRightSections (s t : OldReesOverlapIndex K) :
    CommRingCat.of (OldReesOverlapChart K t) ⟶ Γ(Spec (oldReesRatioLocalization K s t), ⊤) :=
  oldOverlapSpecTop (actualOldReesRatioRight K s t)

theorem original_old_overlap_radius_ratio_literal (s t : OldReesOverlapIndex K) :
    originalOldExceptionalRadiusRatio K s t = reesChartRatio (OriginalCobleOldCoordinateCenter K) s t := by
  unfold originalOldExceptionalRadiusRatio reesChartRatio
  simp only [HomogeneousLocalization.Away.isLocalizationElem, pow_one]
  rfl

theorem actual_old_overlap_base_coefficient_readback
    (s t : OldReesOverlapIndex K) (c : Poly₂ K) :
    (originalOldOverlapLeftSections K s t).hom (algebraMap (Poly₂ K) (OldReesOverlapChart K s) c) =
      (originalOldOverlapRightSections K s t).hom (algebraMap (Poly₂ K) (OldReesOverlapChart K t) c) := by
  let J := OriginalCobleOldCoordinateCenter K
  let j := originalCobleOldLeftEmbedding K
  let p := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
  let l := oldReesRatioLeft K s t
  let r := actualOldReesRatioRight K s t
  let f := originalCobleOldReesAffineToLeft K s
  let g := originalCobleOldReesAffineToLeft K t
  let φ := CommRingCat.ofHom (algebraMap (Poly₂ K) (OldReesOverlapChart K s))
  let ψ := CommRingCat.ofHom (algebraMap (Poly₂ K) (OldReesOverlapChart K t))
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  have h : l ≫ f = r ≫ g := by
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc]
    exact (actual_old_Rees_ratio_native_pullback_square K s t).w
  have hf : f ≫ p = Spec.map φ := reesActualChart_awayι_projToBaseSpec J s
  have hg : g ≫ p = Spec.map ψ := reesActualChart_awayι_projToBaseSpec J t
  have hbase : l ≫ Spec.map φ = r ≫ Spec.map ψ := by
    rw [← hf, ← hg, ← Category.assoc, ← Category.assoc, h]
  have hh := (oldOverlapSpecTop_factor φ l).symm.trans
    ((congrArg (fun k => oldOverlapSpecTop k) hbase).trans (oldOverlapSpecTop_factor ψ r))
  exact congrArg (fun z : CommRingCat.of (Poly₂ K) ⟶
      Γ(Spec (oldReesRatioLocalization K s t), ⊤) => z.hom c) hh

theorem actual_original_old_exceptional_frame_change_on_overlap (s t : OldReesOverlapIndex K) :
    (originalOldOverlapLeftSections K s t).hom (originalCobleOldReesExceptionalRadius K s) *
      (originalOldOverlapLeftSections K s t).hom (reesChartRatio (OriginalCobleOldCoordinateCenter K) s t) =
    (originalOldOverlapRightSections K s t).hom (originalCobleOldReesExceptionalRadius K t) := by
  let l := (originalOldOverlapLeftSections K s t).hom
  have h := original_old_exceptional_radius_times_ratio K s t
  rw [original_old_overlap_radius_ratio_literal K s t] at h
  exact ((map_mul l _ _).symm.trans (congrArg l h)).trans
    (actual_old_overlap_base_coefficient_readback K s t t.val)

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
