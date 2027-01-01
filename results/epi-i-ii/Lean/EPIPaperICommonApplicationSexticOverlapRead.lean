import EPIPaperICommonApplicationLinearCutEvaluation
import EPIPaperIActualOriginalNativeSignedEndpointScalar

/-! The usual degree-d chart reading on the common sextic and coordinate overlap -/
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
local notation "P₀" => space K 1

open EPI.Elliptic.MarkedCubic (oldJet)

open EPI.Incidence.Coble.SlowContacts (endVector)
variable [CharZero K]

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
local notation "δ₀" => originalFrontConductorOverlapDehom K e
omit [CharZero K] in
theorem overlap_le_axis (i : Fin 2) :
    Proj.basicOpen γ (den i) ≤ patch (R:=K) i :=
  Proj.basicOpen_mono _ _ _ ⟨markedSexticForm K e 0,mul_comm _ _⟩

omit [CharZero K] in
theorem overlap_fraction (i : Fin 2) (F : BinaryForm K d) :
    originalFrontConductorOverlapFromBinary K e i (fraction i F) = δ₀ i F.val := by
  change originalFrontConductorOverlapFromBinary K e i (fraction i F) =
    originalFrontConductorOverlapFromBinary K e i
      (ProjCoordinates.normalized K i (ProjCoordinates.dehom K i F.val))
  apply congrArg
  rw [← SectionCurve.read_fraction i F]
  exact (DFunLike.congr_fun (ProjCoordinates.normalized_read K i) (fraction i F)).symm

omit [CharZero K] in
theorem overlap_read (i : Fin 2) (F : BinaryForm K d) :
    (P₀).presheaf.map (homOfLE (overlap_le_axis e i)).op
      ((binaryChart K i d).read (form F)) =
        Proj.awayToSection γ (den i) (δ₀ i F.val) := by
  rw [binary_chart_read,← overlap_fraction e i F]
  have t := Proj.awayMap_awayToSection γ (markedSexticForm_grade K e 0)
    (show den i = MvPolynomial.X i * markedSexticForm K e 0 from mul_comm _ _)
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom t) (fraction i F)).symm

end
end EPI.Incidence.Coble.TwoWeights.Applications
