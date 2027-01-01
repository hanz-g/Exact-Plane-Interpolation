import EPIAffineTestZero

import EPIPullVanishing

/-! Read an upstairs section by a test into the actual blowup over X₀. -/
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
open EPIOneMarkedRees TwoWeights Smoothing EPIShared.ActualAtSitesMatrix
open Bridge EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R]
variable {W : Ten → Fin 2 → R}

abbrev upstairs (W : Ten → Fin 2 → R) (n : ℕ) : (Surface W).Modules :=
  (pullback (down W)).obj (Twist R (n : ℤ))

abbrev raised (W : Ten → Fin 2 → R) {n : ℕ} (F : planeGrading R n) :
    Γ(upstairs W n,⊤) :=
  (down W).pullbackSections (Twist R (n : ℤ)) ⊤ (originalAmbientFormsEquiv R n F)

theorem raised_bijective (d : Separated W) (n : ℕ) :
    Function.Bijective (raised W (n := n)) :=
  (pull_bijective d n).comp (originalAmbientFormsEquiv R n).bijective

theorem read_on_spec {S : Type u} [CommRing S] (l : Copies.SpecOf S ⟶ Surface W)
    (φ : Bin R →+* S) (e : l ≫ down W = affineTest φ) {n : ℕ} (F : planeGrading R n) :
    l.pullbackSections (upstairs W n) ⊤ (raised W F) = 0 ↔ φ (value F) = 0 :=
  (comp_zero l (down W) e (Twist R (n : ℤ))
    (originalAmbientFormsEquiv R n F)).trans (zero_test φ F)


end
end EPI.Incidence.Coble.Hartogs
