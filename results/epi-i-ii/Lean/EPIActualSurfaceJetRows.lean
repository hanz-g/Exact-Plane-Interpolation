import EPIActualExceptionalTest
import EPIMovingCentreSeparation

/-! The exceptional tests on sections of the actual marked surface
are exactly the simultaneous Taylor rows, over any commutative base. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalProperRelativeTwistFrameModule
open scoped AlgebraicGeometry
open ProjectiveMarks BlowCenter AlgebraicGeometry.Scheme.Modules
open EPI.ActualNativeFrameTransport EPI.ActualOpenDualFrame
open EPI.Incidence.Marked hiding X
open Seam EPIOneMarkedRees TwoWeights Smoothing EPIShared.ActualAtSitesMatrix
open Bridge EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]
variable {b : Ten → R × R}
variable (a : Div) (d : Separated (coordinates b)) (i : Ten → Fin 2)

def vanish (s : Γ(upstairs (coordinates b) a.1.toNat,⊤)) : Prop :=
  ∀ j, (sample d (chooseAll d j) (i j) (ordersOf a j)).pullbackSections
    (upstairs (coordinates b) a.1.toNat) ⊤ s = 0

theorem vanish_iff (F : planeGrading R a.1.toNat) :
    vanish a d i (raised (coordinates b) F) ↔ Smoothing.tests a b (value F) = 0 := by
  rw [tests_on_chart _ _ _ i]
  exact forall_congr' fun j =>
    sample_order d (chooseAll d j) (i j) _ (show coordinates b j = markCoordinate (b j) from rfl) F

theorem read_unique (s : Γ(upstairs (coordinates b) a.1.toNat,⊤)) :
    ∃! F : planeGrading R a.1.toNat,
      raised (coordinates b) F = s ∧ (vanish a d i s ↔ Smoothing.tests a b (value F) = 0) := by
  obtain ⟨F,rfl⟩ := (raised_bijective d _).surjective s
  exact ⟨F,⟨rfl,vanish_iff a d i F⟩,fun _ h => (raised_bijective d _).injective h.1⟩

theorem change_charts (i' : Ten → Fin 2) (s : Γ(upstairs (coordinates b) a.1.toNat,⊤)) :
    vanish a d i s ↔ vanish a d i' s := by
  obtain ⟨F,rfl⟩ := (raised_bijective d _).surjective s
  rw [vanish_iff,vanish_iff]

end
end EPI.Incidence.Coble.Hartogs
