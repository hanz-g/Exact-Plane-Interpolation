import TauCeti.AlgebraicGeometry.Geometrically.Connected
import EPIPaperISectionCurveSquares

/-! The rational point of the scheme-theoretic intersection makes both integral curves geometrically connected. -/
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


open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.Normal (Coker)
open EPI.Incidence.Coble.Cusp (fast slow)
open EPI.Incidence.Coble.FiberEquation (curve)
open EPI.Incidence.Coble.CurveEuler (curveMap On HasGenus)
variable {b : ℕ}

open EPI.Incidence.Coble.Normal (Geometric)
open EPI.Incidence.Coble.LocalDisk (LocalModel)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.TangentBase (ConormalPair)
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.CurveEuler (common_point)
variable {s : Bin K} {P : Fin 2 → K}

theorem connected_pair (i : IntegralFiber.IntegralPair v f s)
    (p : Crossing.One v 67 f 6 s P) :
    GeometricallyConnected (curveMap v 67 f) ∧ GeometricallyConnected (curveMap v 6 s) := by
  obtain ⟨t,_,_,u,h,_⟩ := p
  obtain ⟨x,hx⟩ := common_point h u
  obtain ⟨y,hy⟩ := common_point ((sup_comm _ _).trans h) u
  have := i.1
  have := i.2
  exact ⟨TauCeti.geometricallyConnected_of_section hx,
    TauCeti.geometricallyConnected_of_section hy⟩

end
end EPI.Incidence.Coble.SectionCurve
