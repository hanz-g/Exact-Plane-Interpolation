import EPIPaperICommonApplicationActualOldCoordinateReading

/-! Every pair of sections of the same actual twist is read in a single normalized frame, with unit scalar exactly one. -/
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


theorem old_pair_read (s t : Γ((oldTwist K 3).obj,⊤)) {I : (P₀).IdealSheafData}
    (z : RationalSection K I) (ξ : K) (h : I = MarkLine.linear (markedDirection e ξ)) :
    ReadsPair (H:=oldTwist K 3) z s t (EPI.Elliptic.MarkedCubic.value (oldCubic e s) ξ 1)
      (EPI.Elliptic.MarkedCubic.value (oldCubic e t) ξ 1) := by
  refine ⟨_,mark_patch z (normalized_patch e z ξ h),binaryChart K 1 3,1,one_ne_zero,?_,?_⟩
  · exact (normalized_read e z ξ h s).trans (one_mul _).symm
  · exact (normalized_read e z ξ h t).trans (one_mul _).symm

end
end EPI.Incidence.Coble.TwoWeights.Applications
