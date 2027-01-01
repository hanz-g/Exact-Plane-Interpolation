import EPIPaperISectionCurveBoth

/-! The two actual normal lines have degrees minus nine and minus one. -/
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

theorem SamePair.squares {s : Bin K} (h : SamePair v f s)
    (w : On (curveMap v 67 f) (-1) ∧ On (curveMap v 6 s) 0) :
    (normalLine h.swift.cartier).eulerDegree K = -9 ∧
    (normalLine h.gentle.cartier).eulerDegree K = -1 := by
  exact ⟨h.swift.degree (a:=-1) w.1,h.gentle.degree (a:=0) w.2⟩

end
end EPI.Incidence.Coble.SectionCurve
