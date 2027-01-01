import EPIPaperISectionCurveBothRows

/-! Picard classes of the very effective divisors entering the surface pairing. -/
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

abbrev strictClass (e : Function.Injective v) (a : Div) : LineBundleClass (general v) :=
  mk (total v a.1.toNat) *
    mk (ExceptionalWeight.cartier (show Separated (coordsOf v) from separate e)
      (ordersOf a)).toInvertibleSheaf

theorem actual_class [Infinite K] (e : Function.Injective v) (A : Actual v a f)
    (h : (curve v a.1.toNat f).IsEffectiveCartier) : divisor h = strictClass e a := by
  have : IsIntegral (Surface (coordsOf v)) := integral (separate e)
  obtain ⟨_,_,w⟩ := residual_class (total v a.1.toNat) _ (nonzero e A) (total_cut e A)
  exact (congrArg Inv.inv w).trans (inv_inv _)

end
end EPI.Incidence.Coble.SectionCurve
