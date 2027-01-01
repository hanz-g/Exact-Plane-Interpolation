import EPIPaperICriticalActualRelativeReesOffCenterArm
import EPIPaperICriticalActualRelativeReesSecondOpenChart

/-! The original off-marked isomorphism pulled back along the same
nilpotent thickening of the marked DVR. No reduced underlying substitute. -/
namespace EPIPaperI.CriticalActualRelativeReesSecondOffCenter
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter EPIPaperI.CriticalActualRelativeReesChart
open EPIPaperI.CriticalActualRelativeReesOffCenterArm EPIPaperI.CriticalActualRelativeReesSecondOpenChart
open scoped AlgebraicGeometry

noncomputable section
universe u
variable {k : Type u} [Field k]

def originalRelativePlaneToDVR (k : Type u) [Field k] :
    Spec (CommRingCat.of (Plane k)) ⟶ Spec (CommRingCat.of (Base k)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : Base k →+* Plane k))

abbrev OriginalRelativePlaneSecond (k : Type u) [Field k] :=
  pullback (originalRelativePlaneToDVR k) (originalDVRSecond k)

abbrev originalPlaneSecondForget (k : Type u) [Field k] :
    OriginalRelativePlaneSecond k ⟶ Spec (CommRingCat.of (Plane k)) :=
  pullback.fst (originalRelativePlaneToDVR k) (originalDVRSecond k)

private theorem original_rees_second_projection_commutes (p : Marks k) :
    (pullback.fst (originalReesToDVR p) (originalDVRSecond k) ≫ projection p) ≫
        originalRelativePlaneToDVR k =
      pullback.snd (originalReesToDVR p) (originalDVRSecond k) ≫ originalDVRSecond k :=
  (Category.assoc _ _ _).trans (pullback.condition (f := originalReesToDVR p) (g := originalDVRSecond k))

def originalRelativeProjectionSecond (p : Marks k) :
    OriginalReesSecond p ⟶ OriginalRelativePlaneSecond k :=
  pullback.lift (pullback.fst (originalReesToDVR p) (originalDVRSecond k) ≫ projection p)
    (pullback.snd (originalReesToDVR p) (originalDVRSecond k))
    (original_rees_second_projection_commutes p)

theorem original_relative_projection_second_cartesian (p : Marks k) :
    IsPullback (originalRelativeProjectionSecond p)
      (pullback.fst (originalReesToDVR p) (originalDVRSecond k))
      (originalPlaneSecondForget k) (projection p) := by
  let f := originalRelativeProjectionSecond p
  let g := pullback.fst (originalReesToDVR p) (originalDVRSecond k)
  let s := pullback.snd (originalReesToDVR p) (originalDVRSecond k)
  let t := pullback.snd (originalRelativePlaneToDVR k) (originalDVRSecond k)
  have h₁ : f ≫ originalPlaneSecondForget k = g ≫ projection p := pullback.lift_fst _ _ _
  have h₂ : f ≫ t = s := pullback.lift_snd _ _ _
  have hOuter : IsPullback (f ≫ t) g (originalDVRSecond k) (projection p ≫ originalRelativePlaneToDVR k) := by
    rw [h₂]
    exact (IsPullback.of_hasPullback (originalReesToDVR p) (originalDVRSecond k)).flip
  exact hOuter.of_right h₁
    (IsPullback.of_hasPullback (originalRelativePlaneToDVR k) (originalDVRSecond k)).flip

theorem original_relative_projection_second_off_center_isIso (p : Marks k) :
    IsIso (morphismRestrict (originalRelativeProjectionSecond p)
      ((originalPlaneSecondForget k) ⁻¹ᵁ relativeCenterComplement p)) := by
  let V := relativeCenterComplement p
  let g := originalRelativeProjectionSecond p
  let r := originalPlaneSecondForget k
  let V₂ := r ⁻¹ᵁ V
  let h := (original_relative_projection_second_cartesian p).flip
  have houter := (isPullback_morphismRestrict g V₂).flip.paste_horiz h
  rw [← morphismRestrict_ι r V] at houter
  have hside := (isPullback_morphismRestrict (projection p) V).flip
  let _ : IsIso (morphismRestrict (projection p) V) :=
    original_relative_rees_off_center_isIso p
  exact (houter.of_right' hside).isIso_snd_of_isIso

end
end EPIPaperI.CriticalActualRelativeReesSecondOffCenter
