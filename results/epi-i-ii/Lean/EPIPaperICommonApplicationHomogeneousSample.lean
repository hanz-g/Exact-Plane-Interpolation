import EPIPaperICommonApplicationReadInfinitesimalSamples

/-! Homogeneous normalization works over an arbitrary coefficient ring, including the length-two test ring. -/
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


theorem scaled_sample {S : Type u} [CommRing S] (φ : K →+* S) (c : Sˣ) (a : S)
    (F : BinaryForm K d) :
    eval₂Hom φ ![c.val,a] F.val = c.val ^ d *
      evalTrait (binarySample φ ((c⁻¹).val*a)) (in_binary_patch _ _)
        ((binaryChart K 0 d).read (form F)) := by
  have h : F.val.IsHomogeneous d := F.property
  let v : Fin 2 → S := ![1,(c⁻¹).val*a]
  have w : c.val • v = ![c.val,a] := by
    funext i
    fin_cases i
    · change c.val*1 = c.val
      rw [mul_one]
    · change c.val*((c⁻¹).val*a) = a
      rw [← mul_assoc,Units.mul_inv,one_mul]
  rw [read_binary_sample,← w]
  change eval₂ φ _ _ = _ * eval₂ φ _ _
  rw [eval₂_eq_eval_map,eval₂_eq_eval_map,(h.map φ).eval_smul]

end
end EPI.Incidence.Coble.TwoWeights.Applications
