import EPIPaperIOrdinaryAcyclic
import EPIThickeningCentralDivisor

/-! The exceptional twist used by the section test is an actual invertible sheaf. -/
namespace EPI.Incidence.Coble.Hartogs
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.ActualNormalConnecting (bundle)
open EPI.ActualOpenDualFrame
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open ProjectiveMarks BlowCenter
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R] {b : Ten → R × R}

def markedLine (d : Separated (coordinates b)) (a : Div) :
    InvertibleSheaf (Surface (coordinates b)) :=
  bundle _ (pulled_frames (coordinates b) a.1.toNat) ⊗
    (ExceptionalWeight.cartier d (ordersOf a)).toInvertibleSheaf

theorem strict_frames (d : Separated (coordinates b)) (a : Div) : HasNativeCofinalFrames (strict b a) :=
  EPI.ExtRow.Thickening.frames_line (markedLine d a)

end
end EPI.Incidence.Coble.Hartogs
