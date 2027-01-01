import EPIPaperISectionCurveMarked

/-! Read the exceptional factors and the remaining literal strict transform from the pulled section. -/
namespace EPI.Incidence.Coble.SectionCurve
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies (SpecOf)
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.PlaneBase (ofRing)
universe u
variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

open EPI.ActualNormalConnecting
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open ProjectiveMarks BlowCenter BlowBase CentreCohomology
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open Hartogs
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (graded)
attribute [local instance] MvPolynomial.gradedAlgebra Hartogs.over
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div} {f : Bridge.Bin K}

theorem total_cut [Infinite K] (e : Function.Injective v) (A : Actual v a f) :
    (total v a.1.toNat).zeroIdealSheaf (equation v a.1.toNat f) =
      ExceptionalWeight.weight (coordsOf v) (ordersOf a) * FiberEquation.curve v a.1.toNat f :=
  (total_ideal (polynomialForm a.1.toNat f) (down (coordsOf v))).trans
    (FiberEquation.field_curve (separate e) (mem_sections.mp A.mem).1 A.order)

theorem strict_class (e : Function.Injective v) (a : Div) (C : Realized K (Hartogs.strict v a)) :
    mk (bundle _ C.frames) = mk (total v a.1.toNat) *
      mk (ExceptionalWeight.cartier (show Separated (coordsOf v) from separate e) (ordersOf a)).toInvertibleSheaf := by
  rw [← mk_tensorProduct]
  apply mk_eq_mk_iff.mpr
  exact ⟨SheafOfModules.tensorUnderlyingIso (upstairs (coordsOf v) a.1.toNat)
    (ExceptionalWeight.weight (coordsOf v) (ordersOf a)).sheaf⟩

end
end EPI.Incidence.Coble.SectionCurve
