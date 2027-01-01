import EPIPaperISexticOriginalCobleOldActualSeparatorLeftArrow
import EPIPaperISexticOriginalOldExceptionalFrameOverlap

/-! Two arrows into the actual old separator charts agreeing over the
same glued old surface read the same base coefficients. The two
native radius values are related by the literal Rees ratio, even
after the actual common-open pullback. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIOneMarkedRees EPI.CobleReesSeparatorCut
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
private abbrev B (t : actualReesIndex (I K)) (s : Poly₂ K) := CommRingCat.of (Cut (I K) t s)
private abbrev g (t : actualReesIndex (I K)) (s : Poly₂ K) := originalCobleOldActualSeparatorLeftArrow K t s
private abbrev j := originalCobleOldLeftEmbedding K
private abbrev f (t : actualReesIndex (I K)) (s : Poly₂ K) := g K t s ≫ j K
private abbrev c (t : actualReesIndex (I K)) (s : Poly₂ K) := CommRingCat.ofHom (coefficient (I K) t s)

abbrev originalCobleOldSeparatorRead
    (t : actualReesIndex (I K)) (s : Poly₂ K) {Z : Scheme.{u}} (u : Z ⟶ Spec (B K t s)) :
    B K t s ⟶ Γ(Z,⊤) := (Scheme.ΓSpecIso (B K t s)).inv ≫ u.appTop

private theorem actual_separator_read_through_affine
    (t : actualReesIndex (I K)) (s : Poly₂ K) {Z : Scheme.{u}} (u : Z ⟶ Spec (B K t s)) :
    (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv ≫
      (u ≫ Spec.map (c K t s)).appTop =
      (c K t s) ≫ originalCobleOldSeparatorRead K t s u := by
  change (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv ≫
    (u ≫ Spec.map (c K t s)).appTop =
      (c K t s) ≫ (Scheme.ΓSpecIso (B K t s)).inv ≫ u.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

theorem original_coble_old_common_separator_same_base_coefficients
    (t₀ t₁ : actualReesIndex (I K)) (s : Poly₂ K) {Z : Scheme.{u}}
    (u₀ : Z ⟶ Spec (B K t₀ s)) (u₁ : Z ⟶ Spec (B K t₁ s))
    (h : u₀ ≫ f K t₀ s = u₁ ≫ f K t₁ s) (z : Poly₂ K) :
    (originalCobleOldSeparatorRead K t₀ s u₀).hom (coefficient (I K) t₀ s z) =
      (originalCobleOldSeparatorRead K t₁ s u₁).hom (coefficient (I K) t₁ s z) := by
  let _ : IsOpenImmersion (j K) := originalCobleOldLeftEmbedding_isOpenImmersion K
  have hL : u₀ ≫ g K t₀ s = u₁ ≫ g K t₁ s := by
    apply (cancel_mono (j K)).mp
    exact (Category.assoc u₀ (g K t₀ s) (j K)).trans (h.trans
      (Category.assoc u₁ (g K t₁ s) (j K)).symm)
  have hBase : u₀ ≫ Spec.map (c K t₀ s) = u₁ ≫ Spec.map (c K t₁ s) := by
    calc
      _ = u₀ ≫ g K t₀ s ≫ πL K := congrArg (fun z => u₀ ≫ z)
        (originalCobleOldActualSeparatorLeftArrow_over_affine K t₀ s).symm
      _ = (u₀ ≫ g K t₀ s) ≫ πL K := (Category.assoc _ _ _).symm
      _ = (u₁ ≫ g K t₁ s) ≫ πL K := congrArg (fun z => z ≫ πL K) hL
      _ = u₁ ≫ g K t₁ s ≫ πL K := Category.assoc _ _ _
      _ = _ := congrArg (fun z => u₁ ≫ z) (originalCobleOldActualSeparatorLeftArrow_over_affine K t₁ s)
  have hRead := (actual_separator_read_through_affine K t₀ s u₀).symm.trans
    ((congrArg (fun a : Z ⟶ Spec (CommRingCat.of (Poly₂ K)) => (Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))).inv ≫ a.appTop) hBase).trans
      (actual_separator_read_through_affine K t₁ s u₁))
  exact ConcreteCategory.congr_hom hRead z

theorem original_coble_old_common_separator_radius_actual_ratio
    (t₀ t₁ : actualReesIndex (I K)) (s : Poly₂ K) {Z : Scheme.{u}}
    (u₀ : Z ⟶ Spec (B K t₀ s)) (u₁ : Z ⟶ Spec (B K t₁ s))
    (h : u₀ ≫ f K t₀ s = u₁ ≫ f K t₁ s) :
    (originalCobleOldSeparatorRead K t₁ s u₁).hom (coefficient (I K) t₁ s t₁.val) =
      (originalCobleOldSeparatorRead K t₀ s u₀).hom
        (includeChart (I K) t₀ s (reesChartRatio (I K) t₀ t₁)) *
      (originalCobleOldSeparatorRead K t₀ s u₀).hom (coefficient (I K) t₀ s t₀.val) := by
  let φ := includeChart (I K) t₀ s
  let q := reesChartRatio (I K) t₀ t₁
  let a := coefficient (I K) t₀ s
  let R := (originalCobleOldSeparatorRead K t₀ s u₀).hom
  have hR := original_old_exceptional_radius_times_ratio K t₀ t₁
  rw [original_old_overlap_radius_ratio_literal K t₀ t₁] at hR
  have hMul : a t₀.val * φ q = a t₁.val := by
    exact (map_mul φ _ _).symm.trans (congrArg φ hR)
  exact (original_coble_old_common_separator_same_base_coefficients K t₀ t₁ s u₀ u₁ h t₁.val).symm.trans
    ((congrArg R hMul).symm.trans ((map_mul R _ _).trans (mul_comm _ _)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
