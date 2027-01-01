import EPIPaperISectionCurvePicard

/-! Classes and intersection numbers on exactly the same marked pair as the conormal maps. -/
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

structure Numerical (v : Ten → K × K) (f s : Bin K) : Prop where
  pair : SamePair v f s
  separated : Function.Injective v
  swift : divisor pair.swift.cartier = strictClass separated fast
  gentle : divisor pair.gentle.cartier = strictClass separated slow
  numbers : Table K pair.swift.cartier pair.gentle.cartier

theorem numbers [CharZero K] {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}
    (H : LocalModel e v f s P Z)
    (i : IntegralFiber.IntegralPair v f s) (q : Crossing.One v 67 f 6 s P)
    (a : SmoothFiber.SmoothProper v 67 f) (b : SmoothFiber.SmoothProper v 6 s)
    (g : HasGenus (curveMap v 67 f) 2) (j : HasGenus (curveMap v 6 s) 1)
    (w : On (curveMap v 67 f) (-1) ∧ On (curveMap v 6 s) 0) :
    Numerical v f s := by
  have p := same_pair H
  obtain ⟨m,_⟩ := p.matched
  exact ⟨p,m,actual_class m H.fast_smooth.actual p.swift.cartier,
    actual_class m H.smooth.actual p.gentle.cartier,p.intersections i q a b g j w⟩

end
end EPI.Incidence.Coble.SectionCurve
