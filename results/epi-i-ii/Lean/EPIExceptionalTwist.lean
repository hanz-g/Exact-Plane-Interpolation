import EPIExceptionalIdealTest
import EPIFirstOrderSurfaceIff

/-! Sections of the exceptional twist satisfy all equations of vanishing. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open MonoidalCategory
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {b : Ten → R × R} {a : Div}

def strict (b : Ten → R × R) (a : Div) : (Surface (coordinates b)).Modules :=
  upstairs (coordinates b) a.1.toNat ⊗ (ExceptionalWeight.weight (coordinates b) (ordersOf a)).sheaf

def forget (b : Ten → R × R) (a : Div) :
    strict b a ⟶ upstairs (coordinates b) a.1.toNat :=
  includeIdeal _ _

theorem forget_vanish (d : Separated (coordinates b)) (i : Ten → Fin 2)
    (s : Γ(strict b a,⊤)) :
    vanish a d i ((forget b a).app ⊤ s) :=
  fun j => ideal_test (upstairs (coordinates b) a.1.toNat) _ _
    (sample_le d (chooseAll d j) (i j) (ordersOf a)) s

end
end EPI.Incidence.Coble.Hartogs
