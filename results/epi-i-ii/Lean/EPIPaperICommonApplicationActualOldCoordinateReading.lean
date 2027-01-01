import EPIPaperICommonApplicationFramedBinarySubstitution

/-! A single normalized polynomial records an actual section at all rational values of the old coordinate, including zero. -/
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


def oldCubic (s : Γ((oldTwist K 3).obj,⊤)) : BinaryForm K 3 :=
  homogeneousRulingChange 3 (point e 4) 16 0 1 (Classical.choose (binary_form_exists (d:=3) s))

theorem normalized_patch {I : (P₀).IdealSheafData} (z : RationalSection K I) (ξ : K)
    (h : I = MarkLine.linear (markedDirection e ξ)) :
    z.x = rationalAt 1 (16 + ξ * point e 4) := by
  apply OldNodes.section_eq z.base (MarkLine.rational_base 1 _)
  exact z.cut.symm.trans (h.trans (marked_in_chart e ξ))

theorem normalized_read {I : (P₀).IdealSheafData} (z : RationalSection K I) (ξ : K)
    (h : I = MarkLine.linear (markedDirection e ξ)) (s : Γ((oldTwist K 3).obj,⊤)) :
    z.residue (mark_patch z (normalized_patch e z ξ h)) ((binaryChart K 1 3).read s) =
      EPI.Elliptic.MarkedCubic.value (oldCubic e s) ξ 1 := by
  let F := Classical.choose (binary_form_exists (d:=3) s)
  have r : form F = s := Classical.choose_spec (binary_form_exists (d:=3) s)
  unfold oldCubic
  rw [normalized_value]
  exact (congrArg (fun t => z.residue _ ((binaryChart K 1 3).read t)) r.symm).trans
    (read_sample z (normalized_patch e z ξ h) _ F)

end
end EPI.Incidence.Coble.TwoWeights.Applications
