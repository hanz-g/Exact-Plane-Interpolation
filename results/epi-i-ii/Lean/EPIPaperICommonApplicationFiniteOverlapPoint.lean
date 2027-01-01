import EPIPaperICommonApplicationRationalAtFiniteContact
import EPIPaperIActualOriginalPairZeroOldEndpointIdentity

/-! The actual normalized finite parameter and its full plane composite through the sextic overlap -/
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
local notation "φ₁" => originalFrontConductorOverlapPlaneMap K e 1

local notation "π" => Cusp.spot (point e)
variable (r : Fin 9) (b : Bool)
open EPI.Incidence.Coble.ProjCoordinates
local notation "ψ₁" => (MvPolynomial.eval (π (r,b)))
local notation "c" => (contact (point e) (Image.label (r,b)))
variable [CharZero K]
local notation "f₁" => Proj.awayι γ (den 1)
    (SetLike.mul_mem_graded (markedSexticForm_grade K e 0) (ProjCoordinates.lin K 1))
    (by decide : 0 < (6+1 : ℕ))
open RulingPoint
theorem finite_point :
    Spec.map (CommRingCat.ofHom (finiteEval e r b)) ≫ f₁ =
      MarkLine.rationalAt 1 c := by
  have key := Proj.SpecMap_awayLift_awayι_eq ψ₁
    (SetLike.mul_mem_graded (markedSexticForm_grade K e 0) (ProjCoordinates.lin K 1))
    (by decide : 0 < (6+1 : ℕ)) (ProjCoordinates.lin K 1) Nat.one_pos
    (finite_unit e r b) (show IsUnit (ψ₁ (X 1)) by rw [finite_axis]; exact isUnit_one)
  refine key.trans ?_
  rw [← finite_axis_lift e r b]
  rw [CommRingCat.ofHom_comp,Spec.map_comp,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,Category.assoc]
  rfl

theorem finite_front_map :
    f₁ ≫ actualOriginalMarkedSexticToPlane K e =
      Spec.map (CommRingCat.ofHom (φ₁).toRingHom) ≫ ProjectiveMarks.front K := by
  have hf : Spec.map (CommRingCat.ofHom (originalFrontConductorOverlapFromForm K e 1).toRingHom) ≫
      markedSexticSourceChart K e 0 = f₁ :=
    Proj.SpecMap_awayMap_awayι γ (markedSexticForm_grade K e 0)
      (by decide : 0 < 6) (ProjCoordinates.lin K 1) rfl
  rw [← hf]
  exact (actual_original_first_front_overlap_scheme_arrows K e 1).2

end
end EPI.Incidence.Coble.TwoWeights.Applications
