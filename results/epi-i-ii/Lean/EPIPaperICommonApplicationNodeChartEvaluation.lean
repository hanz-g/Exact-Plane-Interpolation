import EPIPaperIScalarComponentsFromCuts
import EPIPaperICommonApplicationJetSupports
import EPIPaperICommonApplicationTwistOfOnePoint

/-! Use the first binary chart for both tangencies and recover the exact homogeneous scaling common to all cuts. -/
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
variable [CharZero K]

open EPI.Incidence.Marked (opens)
local notation "N₀" => OldNodes.tangentPoint (SlowContacts.separated (opens e))
local notation "B₀" => endVector (point e)

open EPI.ProjNegativeHomogeneousMultiplication EPI.ProjHomogeneousSectionFrame
open EPI.Incidence.Image (vanishAt vanishing wedge)
open EPI.Incidence.Image (linear_vanish)

theorem node_base (b : Bool) :
    N₀ b = rationalAt 0 (B₀ b 1 / B₀ b 0) := by
  rw [← nodeJet_reduces,nodeJet,erase_sample,nodeCoordinate_fst]

theorem node_first (b : Bool) : B₀ b 0 ≠ 0 := by
  rw [← jetFirst_fst]
  exact isUnit_iff_ne_zero.mp (TrivSqZeroExt.isUnit_iff_isUnit_fst.mp (jetFirst_unit e b))

theorem node_patch (b : Bool) : ⊤ ≤ (N₀ b) ⁻¹ᵁ patch 0 := by
  rw [node_base,sample_map,Scheme.Hom.comp_preimage]
  unfold patch
  rw [← ProjCoordinates.inclusion_range,Scheme.Hom.preimage_opensRange,Scheme.Hom.preimage_top]

theorem node_homogeneous (b : Bool) (F : BinaryForm K d) :
    B₀ b 0 ^ d * evalTrait (N₀ b) (node_patch e b)
      ((binaryChart K 0 d).read (form F)) = eval (B₀ b) F.val := by
  have z : B₀ b 0 • ray 0 (B₀ b 1 / B₀ b 0) = B₀ b := by
    funext i
    fin_cases i
    · change B₀ b 0 * 1 = _
      rw [mul_one]
      rfl
    · change B₀ b 0 * (B₀ b 1 / B₀ b 0) = B₀ b 1
      rw [mul_div_cancel₀ _ (node_first e b)]
  have h := node_patch e b
  change B₀ b 0 ^ d * evalTrait (N₀ b) h ((binaryChart K 0 d).read (form F)) = _
  revert h
  rw [node_base,sample_map]
  intro h
  rw [read_on_standard,sample_eval,← F.property.eval_smul,z]

end
end EPI.Incidence.Coble.TwoWeights.Applications
