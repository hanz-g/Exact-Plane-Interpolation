import EPIPaperICriticalProperRelativeGlue
import EPIPaperICriticalActualRelativeAffineReesProper

/-! Properness of the actual full-DVR glued projection, not of an
arbitrary comparison map. This is local for precisely its actual span cover. -/
namespace EPIPaperI.CriticalOriginalRelativeGluedProjectionProper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeAffineReesProper
open EPIPaperI.CriticalProperRelativeTwoOpenOverlap
open EPIPaperI.CriticalProperRelativeBaseCover
open EPIPaperI.CriticalProperRelativeGlue

set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [Field k]

private theorem proper_of_cartesian_left {T U X Y : Scheme.{u}}
    {f : T ⟶ X} {g : T ⟶ U} {π : X ⟶ Y} {i : U ⟶ Y}
    (h : IsPullback f g π i) (hg : IsProper g) :
    IsProper (pullback.snd π i) := by
  have hcomp : h.isoPullback.hom ≫ pullback.snd π i = g := h.isoPullback_hom_snd
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsProper : MorphismProperty Scheme.{u})
    h.isoPullback.hom (pullback.snd π i)).mp
      (Eq.mpr (congrArg (fun v : T ⟶ U ↦ IsProper v) hcomp) hg)

theorem original_relative_two_open_projection_isProper (p : Marks k)
    (hp : Function.Injective (centralMarks p)) :
    IsProper (originalRelativeTwoOpenProjection p hp) := by
  let π := originalRelativeTwoOpenProjection p hp
  have hρ : IsProper (projection p) := original_relative_affine_rees_projection_isProper p hp
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (f := π) (properSpanOpenCover p)
  intro j
  change WalkingSpan at j
  rcases j with (_ | _ | _)
  · change IsProper (pullback.snd π (baseOverlapLeft p ≫ properBaseLeft k))
    have hov : IsIso (overlapProjection p) := original_full_DVR_actual_overlap_isIso p hp
    exact proper_of_cartesian_left (originalRelativeTwoOpen_overlap_cartesian p hp).flip
      (inferInstanceAs (IsProper (overlapProjection p)))
  · change IsProper (pullback.snd π (properBaseLeft k))
    exact proper_of_cartesian_left (originalRelativeTwoOpen_left_cartesian p hp).flip hρ
  · change IsProper (pullback.snd π (properBaseRight p))
    exact proper_of_cartesian_left (originalRelativeTwoOpen_right_cartesian p hp).flip
      (inferInstanceAs (IsProper (𝟙 (originalProjectiveComplement p).toScheme)))

end
end EPIPaperI.CriticalOriginalRelativeGluedProjectionProper
