import EPIPaperICommonLiftPanelAtCentre

/-! Use the same polynomial identity to build the section and read both entries of its transition. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter Hartogs BinaryFrame Bridge
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProperRelativeTwistFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Proj.twistingSheaf
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {d : ℕ}


open Copies (SpecOf)
open EPIPaperI.CriticalActualRelativeReesSecondProjectiveFrame
open RadialChart (radius restrictRing RingOf)
variable {b : Ten → R × R} {j : Ten}
 (h : Separated (coordinates b)) (L : ProjectiveMarks.Window (coordinates b) j) (i : Fin 2)

variable {U W : (Surface (coordinates b)).Opens}


variable {a : Div} (H : planeGrading R a.1.toNat) {e : R} {z : Bin R}
  (r : Expanded (b j) i (ordersOf a j) (Hartogs.value H) e z)

def on_disc (r : Expanded (b j) i (ordersOf a j) (Hartogs.value H) e z) :
    (exceptionalPanel h L i).Equation a H (parameter b e) :=
  equation_of_expansion h L i H e (PlaneBlowup.strict (b j) i (ordersOf a j) (Hartogs.value H)) z r

theorem disc_off : (on_disc h L i H r).off = radiusRing h L i z := rfl

theorem disc_equation :
    (on_disc h L i H r).eqn =
      (show Γ(Surface (coordinates b),(exceptionalPanel h L i).domain) from
        radiusRing h L i (PlaneBlowup.strict (b j) i (ordersOf a j) (Hartogs.value H))) •
          ((exceptionalPanel h L i).line a).section₀ := rfl

end
end EPI.Incidence.Coble.TwoWeights.Lift
