import EPIPaperISectionCurveTable

/-! Specialization on the unscaled pair on the ten-point blowup. -/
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

theorem SamePair.intersections (p : SamePair v f s)
    (i : IntegralFiber.IntegralPair v f s) (q : Crossing.One v 67 f 6 s P)
    (a : SmoothFiber.SmoothProper v 67 f) (b : SmoothFiber.SmoothProper v 6 s)
    (g : HasGenus (curveMap v 67 f) 2) (j : HasGenus (curveMap v 6 s) 1)
    (w : On (curveMap v 67 f) (-1) ∧ On (curveMap v 6 s) 0) :
    Table K p.swift.cartier p.gentle.cartier := by
  obtain ⟨m,_⟩ := p.matched
  have := CentreCohomology.projective (coordsOf v)
  have : SmoothOfRelativeDimension 2 (general v ↘ Spec (.of K)) :=
    RadialChart.surface_smooth (show Separated (coordsOf v) from Hartogs.separate m)
  have := i.1
  have := i.2
  have : SmoothOfRelativeDimension 1 ((curve v 67 f).subscheme ↘ Spec (.of K)) := a.1
  have : SmoothOfRelativeDimension 1 ((curve v 6 s).subscheme ↘ Spec (.of K)) := b.1
  obtain ⟨cf,cs⟩ := connected_pair i q
  have : GeometricallyConnected ((curve v 67 f).subscheme ↘ Spec (.of K)) := cf
  have : GeometricallyConnected ((curve v 6 s).subscheme ↘ Spec (.of K)) := cs
  obtain ⟨t,_,_,u,e,_⟩ := q
  have z := p.squares w
  exact table (K:=K) (X:=general v) u e p.swift.cartier p.gentle.cartier g j z.1 z.2

end
end EPI.Incidence.Coble.SectionCurve
