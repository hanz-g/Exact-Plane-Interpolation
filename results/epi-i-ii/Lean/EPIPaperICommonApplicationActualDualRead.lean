import EPIPaperIScalarTraitChangeOfFrame

/-! All the cubic sections have one change-of-frame unit at a fixed end, even when read on the original total space. -/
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
local notation "N₀" => OldNodes.tangentPoint (SlowContacts.separated (opens e))


theorem nodeJet_full (b : Bool) {Y : Scheme.{u}} (q : P₀ ⟶ Y) {U : Y.Opens}
    (h : (N₀ b ≫ q) (IsLocalRing.closedPoint K) ∈ U) :
    ⊤ ≤ (nodeJet e b ≫ q) ⁻¹ᵁ U := by
  rw [← nodeJet_reduces,Category.assoc] at h
  intro x _
  change (nodeJet e b ≫ q) x ∈ U
  rw [← jet_unique_point x]
  exact h

theorem nodeJet_read (b : Bool) {Y : Scheme.{u}} (q : P₀ ⟶ Y) {U : Y.Opens}
    {A : Y.Modules} (w : (Scheme.Modules.pullback q).obj A ≅ (oldTwist K 3).obj)
    (f : LineFrame A U) (h : ⊤ ≤ (nodeJet e b ≫ q) ⁻¹ᵁ U) :
    ∃ d : (DualNumber K)ˣ, ∀ s : Γ(A,⊤),
      oldJet (oldCubic e (pullVia q w s)) b =
        d.val * evalTrait (nodeJet e b ≫ q) h (f.read s) := by
  have t : ⊤ ≤ (nodeJet e b) ⁻¹ᵁ (q ⁻¹ᵁ U) := h
  obtain ⟨u,a⟩ := trait_unit (H:=oldTwist K 3) (nodeJet e b) t (nodeJet_patch e b)
    ((f.onPreimage q).via w) (binaryChart K 0 3)
  refine ⟨(jetFirst_unit e b).unit^3 * u,fun s => ?_⟩
  rw [read_jet_at_node,a,LineFrame.via_preimage_read,trait_comp _ q h t,← mul_assoc]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Applications
