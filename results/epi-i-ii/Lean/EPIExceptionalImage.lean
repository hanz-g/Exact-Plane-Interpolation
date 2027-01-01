import EPIVanishExceptional
import EPIActualCartierRestriction

/-! A section of the pulled back plane twist passes the simultaneous Taylor
tests exactly when it comes from a unique section of the exceptional twist. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory Opposite
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open ProjectiveMarks BlowCenter BlowBase AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Transverse EPI.Incidence.Coble.Normal Smoothing MarkedSlice
open MonoidalCategory
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open EPI.ActualNormalConnecting (bundle)
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {b : Ten → R × R} {a : Div}


def vector {X : Scheme.{u}} (L : InvertibleSheaf X) : FiniteLocallyFreeSheaf X :=
  ⟨L.obj,inferInstance,inferInstance⟩

theorem image_iff (d : Separated (coordinates b)) (i : Ten → Fin 2)
    (s : Γ(upstairs (coordinates b) a.1.toNat,⊤)) :
    vanish a d i s ↔ ∃! r : Γ(strict b a,⊤), (forget b a).app ⊤ r = s := by
  constructor
  · intro h
    exact lift_ideal (ExceptionalWeight.weight (coordinates b) (ordersOf a))
      (vector (bundle _ (pulled_frames (coordinates b) a.1.toNat))) s
      (vanish_exceptional d i s h)
  · rintro ⟨r,rfl,_⟩
    exact forget_vanish d i r

end
end EPI.Incidence.Coble.Hartogs
