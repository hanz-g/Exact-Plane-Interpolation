import EPIPaperICommonApplicationSexticOverlapRead

/-! Read a binary form of any degree at the two actual normalization endpoints -/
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
local notation "axis" => actualOriginalPairZeroEndpointAxis
local notation "endB" => actualOriginalPairZeroBinaryEndpoint K e
local notation "den" => originalFrontConductorOverlapDen K e
local notation "γ" => markedBinaryGrade K
theorem endpoint_den (b : Bool) :
    ⊤ ≤ endB b ⁻¹ᵁ Proj.basicOpen γ (den (axis b)) :=
  (actual_original_pair_zero_endpoint_native_dehom_readback K e b 1).choose

theorem endpoint_patch (b : Bool) :
    ⊤ ≤ endB b ⁻¹ᵁ patch (R:=K) (axis b) := by
  intro x hx
  exact overlap_le_axis e _ (endpoint_den e b hx)

theorem endpoint_homogeneous (b : Bool) (F : BinaryForm K d) :
    evalTrait (endB b) (endpoint_patch e b)
      ((binaryChart K (axis b) d).read (form F)) =
        eval (Image.branch (point e) (none,b)) F.val := by
  rw [← trait_restrict (endB b) (endpoint_patch e b) (endpoint_den e b)
      (homOfLE (overlap_le_axis e (axis b))),overlap_read]
  exact (actual_original_pair_zero_endpoint_native_dehom_readback K e b F.val).choose_spec

end
end EPI.Incidence.Coble.TwoWeights.Applications
