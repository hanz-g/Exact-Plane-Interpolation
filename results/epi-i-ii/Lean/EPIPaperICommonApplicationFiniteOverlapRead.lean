import EPIPaperICommonApplicationOnePairOfFastContacts

/-! Dehomogenization at any finite marked branch on the sextic overlap -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.Incidence.Coble.ProjCoordinates (space graded lin inclusion dehom affineRead)
open EPI.Incidence.Coble.SectionCurve (form twist patch fraction)
open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.CobleOppositeRuling
open Proj.twistingSheaf BinaryFrame
open EPI.Incidence.Coble.FirstNormalNativeConductor
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {d : ℕ}
open SectionCurve (read_fraction parameter parameter_over)
open ProjCoordinates (single standard)
open EPI.Incidence.Coble.PlaneBlowup (ray)
open EPI.Incidence.Coble.Copies (SpecOf)

open EPI.Incidence.Coble.MarkLine (rationalAt valueAt)
open MvPolynomial

open scoped Matrix
open EPI.Elliptic.MarkedCubic (value)

open EPI.Incidence.Marked (FieldOfDefinition point)
open Branch
attribute [local instance] oldProjectiveOver
variable (e : FieldOfDefinition →+* K)

open EPI.Elliptic.MarkedCubic (oldJet)

open EPI.Incidence.Coble.SlowContacts (endVector)


open EPI.Incidence.Marked (opens)

open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open EPI.Incidence.Image (vanishAt vanishing wedge)
open EPI.Incidence.Image (linear_vanish)
open MonoidalCategory

open EPI.Incidence.Coble.FirstNormalNativeLine
open HomogeneousLocalization
open EPI.Incidence.Coble.FastCurve (indexOf)
local notation "den" => originalFrontConductorOverlapDen K e
local notation "γ" => markedBinaryGrade K
open EPI.Incidence.Coble.NormalBase
open EPI.Elliptic.MarkedCubic (pair_value_ne plane_value_ne)

open EPI.Incidence.Marked (point_solves contact orbit_eq)
open EPI.Elliptic.MarkedCubic (bridgeValue bridge_values)

open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FastCurve (ordered_index)
local notation "S₁" => OriginalFrontConductorOverlap K e 1
local notation "F₀" => markedSexticForm K e 0
local notation "δ" => originalFrontConductorOverlapDehom K e 1
local notation "P" => MvPolynomial (Fin 2) K
local notation "π" => Cusp.spot (point e)
variable (r : Fin 9) (b : Bool)
theorem finite_axis : MvPolynomial.eval (π (r,b)) (MvPolynomial.X 1) = 1 := by
  rw [MvPolynomial.eval_X]
  rfl

theorem finite_front [CharZero K] :
    MvPolynomial.eval (π (r,b)) F₀ ≠ 0 :=
  FastCurve.chart_at e (r,b)

theorem finite_unit [CharZero K] :
    IsUnit (MvPolynomial.eval (π (r,b)) (den 1)) := by
  unfold originalFrontConductorOverlapDen
  rw [map_mul,finite_axis,mul_one]
  exact isUnit_iff_ne_zero.mpr (finite_front e r b)

variable [CharZero K]

def finiteEval : S₁ →+* K :=
  Away.lift γ (MvPolynomial.eval (π (r,b))) (finite_unit e r b)

theorem finite_dehom (T : P) :
    finiteEval e r b (δ T) = MvPolynomial.eval (π (r,b)) T := by
  let f := MvPolynomial.eval (π (r,b))
  have one : f (MvPolynomial.X 1) = 1 := finite_axis e r b
  have key := Away.lift_comp_awayMap (𝒜:=γ) f (markedSexticForm_grade K e 0)
    (show den 1 = (MvPolynomial.X 1 : P) * F₀ from mul_comm _ _) (finite_unit e r b)
    (one ▸ isUnit_one)
  let U := ((ProjCoordinates.normalized K 1).comp (ProjCoordinates.dehom K 1)) T
  refine (RingHom.congr_fun key U).trans ?_
  change Away.lift γ f (one ▸ isUnit_one)
    (((ProjCoordinates.normalized K 1).comp (ProjCoordinates.dehom K 1)) T) = f T
  rw [ProjCoordinates.composite]
  exact RingHom.congr_fun (f.lift_comp_aeval_awayXRatio 1 one) T

end
end EPI.Incidence.Coble.TwoWeights.Applications
