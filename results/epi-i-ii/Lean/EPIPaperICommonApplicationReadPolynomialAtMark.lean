import EPIPaperICommonApplicationAffineReadAtAScalar

/-! The residue in the standard frame is exactly polynomial evaluation, with the same scalar normalization in all sections. -/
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

open Branch
variable [(space K 1).Over (Spec (.of K))] {I : (space K 1).IdealSheafData}
    (p : RationalSection K I) {i : Fin 2} {a : K}


theorem mark_patch (h : p.x = rationalAt i a) :
    (I.support : Set (space K 1)) ⊆ (patch (R:=K) i : Set (space K 1)) := by
  rw [p.cut,Scheme.Hom.support_ker,h,
    (MarkLine.rationalAt i a).isClosedEmbedding.isClosed_range.closure_eq]
  unfold patch
  rw [← ProjCoordinates.inclusion_range,← ProjCoordinates.standard_range]
  rintro _ ⟨y,rfl⟩
  exact ⟨MarkLine.valueAt a y,rfl⟩

theorem read_sample (h : p.x = rationalAt i a)
    (w : (I.support : Set (space K 1)) ⊆ (patch (R:=K) i : Set (space K 1))) (F : BinaryForm K d) :
    p.residue w ((binaryChart K i d).read (form F)) = eval (ray i a) F.val := by
  change evalTrait p.x (p.full w) ((binaryChart K i d).read (form F)) = _
  generalize_proofs hw
  revert hw
  rw [h,sample_map]
  intro hw
  rw [read_on_standard,sample_eval]

end
end EPI.Incidence.Coble.TwoWeights.Applications
