import EPIPaperICommonApplicationFiniteOverlapPoint
import EPIPaperICommonApplicationFiniteOverlapDirection
import EPIPaperICommonApplicationReadLiftedTangent

/-! Every branch of each of the nine finite double points reads its own tangent on the original simultaneous blowup -/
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
local notation "F₀" => markedSexticForm K e 0
local notation "δ" => originalFrontConductorOverlapDehom K e 1
local notation "φ₁" => originalFrontConductorOverlapPlaneMap K e 1

variable (r : Fin 9) (b : Bool)
open EPI.Incidence.Coble.ProjCoordinates
local notation "c" => (contact (point e) (Image.label (r,b)))
variable [CharZero K]
local notation "f₁" => Proj.awayι γ (den 1)
    (SetLike.mul_mem_graded (markedSexticForm_grade K e 0) (ProjCoordinates.lin K 1))
    (by decide : 0 < (6+1 : ℕ))
open RulingPoint

open ProjectiveMarks BlowBase BlowCenter Copies RadialChart ReesChange
local notation "N" => FastContacts.numerator e r b
local notation "R" => (fun i : Fin 2 => δ (N i))
local notation "ℓ" => δ (Cusp.linear (point e) (r,b))
local notation "D" => δ F₀
local notation "M" => specialList e (indexOf r)
local notation "V₀" => FastContacts.oldVector e r b
local notation "ep" => finiteEval e r b
open Scheme.IdealSheafData
open PlaneBase (ofRing)
local notation "ν₀" => actualOriginalMarkedSexticToPlane K e

theorem finite_factor :
    BranchFactor M φ₁ ep D ℓ R :=
  ⟨finite_scalars e r b,at_branch e r b,front_at_mark e r b,displaced e r b⟩

theorem finite_tangent (d : Separated (specialList e))
    (q : ProjCoordinates.space K 1 ⟶ BlowBase.central e) (hq : q ≫ down (specialList e) = ν₀)
    (i : Fin 2) (n : V₀ i ≠ 0) :
    MarkLine.rationalAt 1 c ≫ q =
      MarkLine.rationalAt i (V₀ i.rev / V₀ i) ≫ OldNodes.exceptional d (indexOf r) := by
  let J := centre (specialList e)
  have t : (J.comap ν₀).IsEffectiveCartier := by
    have : (J.comap ν₀ * J.comap ν₀).IsEffectiveCartier := by
      rw [← pow_two]
      change (((centre (specialList e)).comap ν₀)^2).IsEffectiveCartier
      rw [actual_original_first_global_conductor_square_ideal K e]
      exact actual_original_first_conductor_square_cartier K e
    exact this.of_mul_left
  have a : (f₁ ≫ q) ≫ down (specialList e) = ofRing (φ₁).toRingHom ≫ front K := by
    rw [Category.assoc,hq]
    exact finite_front_map e
  have h : (J.comap ((f₁ ≫ q) ≫ down (specialList e))).IsEffectiveCartier := by
    rw [Category.assoc,hq,comap_comp]
    exact t.comap _
  have w := chart_lift_direction (i:=i) d (f₁ ≫ q) a h (finite_factor e r b)
    (by rw [directionAtMark e r b];exact n)
  rw [directionAtMark,directionAtMark] at w
  rw [← finite_point e r b,Category.assoc]
  exact w

end
end EPI.Incidence.Coble.TwoWeights.Applications
