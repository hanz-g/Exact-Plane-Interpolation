import EPIPaperICommonApplicationFiniteOverlapRead
import EPIPaperIActualOriginalMarkedPairFrontOverlap
import EPIPaperIActualOriginalPairZeroRadialWindow

/-! The actual front coordinates factor by the single chosen branch equation, with exactly the old tangent vector -/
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
local notation "φ₁" => originalFrontConductorOverlapPlaneMap K e 1

local notation "π" => Cusp.spot (point e)
variable (r : Fin 9) (b : Bool)
open ProjectiveMarks BlowBase BlowCenter Copies RadialChart ReesChange
local notation "N" => FastContacts.numerator e r b
local notation "R" => (fun i : Fin 2 => δ (N i))
local notation "ℓ" => δ (Cusp.linear (point e) (r,b))
local notation "D" => δ F₀
local notation "M" => specialList e (indexOf r)
local notation "V₀" => FastContacts.oldVector e r b
local notation "ep" => finiteEval e r b
theorem displaced (k : Fin 2) :
    D * φ₁ (ProjectiveMarks.delta M k) = ℓ * R k := by
  rw [← map_mul,← FastContacts.divides e r b k]
  let a := M k
  have hC : δ (Image.pull (point e) (C a)) = φ₁ (C a) :=
    (((δ).comp (Image.pull (point e))).commutes a).trans ((φ₁).commutes a).symm
  change D * φ₁ (X k - C a) = δ (Image.pull (point e) (X k.succ - C a * X (0 : Fin 3)))
  simp only [map_sub,map_mul,Image.pull_X,hC]
  rw [Image.pull_X (point e) k.succ]
  change D * (φ₁ (X k) - φ₁ (C a)) = δ (markedSexticForm K e k.succ) - φ₁ (C a) * D
  rw [actual_original_marked_pair_front_coordinate K e 1 k]
  ring

variable [CharZero K]

theorem directionAtMark (k : Fin 2) : ep (R k) = V₀ k :=
  finite_dehom e r b (N k)

theorem at_branch : ep ℓ = 0 := by
  rw [finite_dehom]
  exact Image.vanish_self _

theorem finite_scalars (a : K) : ep (algebraMap K S₁ a) = a := by
  rw [← (δ).commutes a,finite_dehom]
  change MvPolynomial.eval (π (r,b)) (C a) = a
  rw [MvPolynomial.eval_C]

theorem front_at_mark : ep D ≠ 0 := by
  rw [finite_dehom]
  exact finite_front e r b

end
end EPI.Incidence.Coble.TwoWeights.Applications
