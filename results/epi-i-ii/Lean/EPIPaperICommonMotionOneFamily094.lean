import EPIPaperICommonNestedFamily094
import EPIPaperICommonMotionGlobalSequence094
import EPIPaperICommonMotionChartComparison094

/-! I 2.6. A single ordered family over the pointed base and the actual directed KS row. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting
open EPI.Incidence.NormalDirections.Tangent
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.Limits
open scoped AlgebraicGeometry Classical
universe u
variable {X Y : Scheme.{u}}
open EPI.Incidence.NormalDirections
open TauCeti.AlgebraicGeometry
open EPI.ExtRow
open EPI.Incidence.NormalDirections.Nested
variable {Z : Scheme.{u}}
open EPI.ExtRow.Thickening

section
/-! Paper I, Proposition 2.6. One blowdown over the whole marked base. -/
variable (K : Type u) [Field K] {S : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (p : Z ⟶ S) {r : X ⟶ Z} (b : IsPullback r (X ↘ Spec (.of K)) p s)
  (G : Z ⟶ Y) (v : Directions K s)

/-- The same blowdown on the family is used in every tangent direction. -/
def directedMap : total K p v ⟶ Y := Limits.pullback.fst p v.val ≫ G

theorem directed_over (hg : G ≫ Y ↘ Spec (.of K) = p ≫ S ↘ Spec (.of K)) :
    (directedMap K s p G v).IsOver (Spec (.of K)) := by
  constructor
  change (Limits.pullback.fst p v.val ≫ G) ≫ _ = Limits.pullback.snd p v.val ≫ dualBase K
  rw [Category.assoc,hg,← Category.assoc,Limits.pullback.condition,Category.assoc,v.property.2]

omit [Y.Over (Spec (.of K))] in
theorem directed_centre {π : X ⟶ Y} (h : r ≫ G = π) :
    inclusion K p v b ≫ directedMap K s p G v = π := by
  refine (Category.assoc (inclusion K p v b) (Limits.pullback.fst p v.val) G).symm.trans ?_
  have f : inclusion K p v b ≫ Limits.pullback.fst p v.val = r :=
    Limits.pullback.lift_fst _ _ _
  exact (congrArg (fun l : X ⟶ Z => l ≫ G) f).trans h
end

section
/-! Paper I, Proposition 2.6. Translations of the same ordered family with four marked points fixed. -/
variable (K : Type u) [Field K] {S : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (p : Z ⟶ S) {r : X ⟶ Z} (b : IsPullback r (X ↘ Spec (.of K)) p s)
  (G : Z ⟶ Y) {π : X ⟶ Y} [π.IsOver (Spec (.of K))] (hg : r ≫ G = π)
  {ι : Type*} (E : ι → X.IdealSheafData) (a : axesOn E (baseForms K π))
  (F : Option (Fin 3) ↪ ι)

def fixes (d : ι → Fin 2 → K) : Prop :=
  ∀ j, d (F j) = 0

/-- First-order description in affine coordinates. This asks for the
incidence relation on the pullback of one family, with arbitrary
translations off the frame. It imposes no condition on cohomology. -/
def hasTranslations : Prop :=
  ∀ d : ι → Fin 2 → K, fixes K F d → ∃ v : Directions K s,
    movingCentres K (inclusion K p v b) (directedMap K s p G v)
      (directed_centre K s p b G v hg) (parameterOn K (projection K p v)) E a d

variable [HasBiproduct (slots E)]

/-- We separate the calculation of the four projective velocities
from the lifting of the remaining marked points. -/
def frameFields : Prop :=
  ∀ c : ι → Fin 2 → K, ∃ (w : unitLine X ⟶ functional (baseForms K π)) (d : ι → Fin 2 → K),
    hasVelocity K E (w ≫ sample E a) d ∧ fixes K F (c-d)

variable [Flat p] [LocallyOfFinitePresentation p] [Smooth (X ↘ Spec (.of K))]

def directedRow (v : Directions K s) : ExtRow (tangent K X) (unitLine X) :=
  ksExtension K (surface K (inclusion K p v b) (directionParameter K s p b v))

theorem directed_KS (v : Directions K s) :
    boundaryOne (directedRow K s p b v) = kodairaSpencer K s p b v := rfl
end

section
/-! Paper I, Proposition 2.6. Lifting all constant lists by actual directions and one field. -/
variable (K : Type u) [Field K] {S : Scheme.{u}} [S.Over (Spec (.of K))]
  (s : Spec (.of K) ⟶ S) [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  (p : Z ⟶ S) {r : X ⟶ Z} (b : IsPullback r (X ↘ Spec (.of K)) p s)
  (G : Z ⟶ Y) {π : X ⟶ Y} [π.IsOver (Spec (.of K))] (hg : r ≫ G = π)
  {ι : Type*} (E : ι → X.IdealSheafData) (a : axesOn E (baseForms K π))
  (F : Option (Fin 3) ↪ ι)
  (hG : G ≫ Y ↘ Spec (.of K) = p ≫ S ↘ Spec (.of K))
  [Flat p] [LocallyOfFinitePresentation p] [Smooth (X ↘ Spec (.of K))]
  [Fintype ι] [HasBiproduct (slots E)]
  [(baseForms K π).IsFinitePresentation]
  [∀ i, ((Scheme.Modules.pullback (E i).subschemeι).obj (baseForms K π)).IsFinitePresentation]
  [∀ i, UniversallyClosed ((E i).subscheme ↘ Spec (.of K))]
  [∀ i, GeometricallyIntegral ((E i).subscheme ↘ Spec (.of K))]

include hG in
theorem directed_motion
    (m : hasTranslations K s p b G hg E a F) (adj : frameFields K E a F)
    (v : unitLine X ⟶ ⨁ (slots E)) :
    ∃ (d : Directions K s)
      (f : (directedRow K s p b d).E ⟶ functional (baseForms K π))
      (w : unitLine X ⟶ functional (baseForms K π)),
      (directedRow K s p b d).i ≫ f = fieldMap K π ∧
        chartMotions (fieldMap K π) (sample E a) (directedRow K s p b d) f w v := by
  obtain ⟨c,hc⟩ := velocity_exists K E v
  obtain ⟨w,l,hw,hl⟩ := adj c
  obtain ⟨d,hd⟩ := m _ hl
  have := directed_over K s p G d hG
  let z := directed_centre K s p b G d hg
  let t := directionParameter K s p b d
  have ht := direction_induced K s p b d
  refine ⟨d,transposeMap (totalForms K _ _ z),w,total_field_left K _ _ z t,?_⟩
  exact moving_charts K _ _ z t _ ht E a w v c l hc hw hd
end

end
end EPI.Incidence.PlaneMotion
