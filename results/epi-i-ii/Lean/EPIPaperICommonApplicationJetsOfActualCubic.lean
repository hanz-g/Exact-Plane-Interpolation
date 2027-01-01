import EPIPaperICommonApplicationTwoJetCoordinates

/-! One literal first-order map on the old component reads all actual cubic sections, with the same unit at each marked end. -/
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
local notation "inK" => TrivSqZeroExt.inlHom K K

open EPI.Incidence.Coble.SlowContacts (endVector)
local notation "D₂" => DualNumber K
variable [CharZero K]


def nodeJet (e : FieldOfDefinition →+* K) (b : Bool) : SpecOf D₂ ⟶ P₀ :=
  binarySample inK (nodeCoordinate e b)

theorem nodeJet_patch (b : Bool) : ⊤ ≤ (nodeJet e b) ⁻¹ᵁ patch 0 :=
  in_binary_patch _ _

theorem read_jet_at_node (s : Γ((oldTwist K 3).obj,⊤)) (b : Bool) :
    oldJet (oldCubic e s) b =
      jetFirst e b ^ 3 * evalTrait (nodeJet e b) (nodeJet_patch e b)
        ((binaryChart K 0 3).read s) := by
  let F := Classical.choose (binary_form_exists (d:=3) s)
  have r : form F = s := Classical.choose_spec (binary_form_exists (d:=3) s)
  have l : oldJet (oldCubic e s) b = eval₂Hom inK ![jetFirst e b,jetSecond K b] F.val := by
    unfold oldJet oldCubic
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,normalized_eval₂]
    · rfl
    · rfl
  rw [l,← r]
  exact scaled_sample inK (jetFirst_unit e b).unit (jetSecond K b) F

end
end EPI.Incidence.Coble.TwoWeights.Applications
