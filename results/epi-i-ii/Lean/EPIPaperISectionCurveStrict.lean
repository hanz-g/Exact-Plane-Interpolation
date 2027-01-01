import EPIPaperISectionCurveTotal

/-! Every rigid realization of a polynomial with exact orders cuts its literal strict transform. -/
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


theorem actual_ideal [Infinite K] (e : Function.Injective v) (A : Actual v a f)
    (C : Realized K (Hartogs.strict v a)) : C.ideal = FiberEquation.curve v a.1.toNat f := by
  have : IsIntegral (Surface (coordsOf v)) := integral (separate e)
  exact identify (K:=K) (total v a.1.toNat) _ (nonzero e A) (total_cut e A)
    (ExceptionalWeight.cartier (show Separated (coordsOf v) from separate e) _)
    (bundle _ C.frames) (strict_class e _ C) C.rank C.nz

end
end EPI.Incidence.Coble.SectionCurve
