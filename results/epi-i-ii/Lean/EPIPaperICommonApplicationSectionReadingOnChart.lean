import EPIPaperICommonApplicationNativeBinaryChart

/-! Evaluation of an actual twist section in its coordinate frame at every affine parameter, including the zero parameter. -/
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


theorem read_on_standard {S : Type u} [CommRing S] (i : Fin 2) (F : BinaryForm K d)
    (φ : MvPolynomial (Fin 1) K →+* S)
    (h : ⊤ ≤ (ofRing φ ≫ inclusion K i) ⁻¹ᵁ patch i) :
    evalTrait (ofRing φ ≫ inclusion K i) h ((binaryChart K i d).read (form F)) =
      φ (ProjCoordinates.dehom K i F.val) := by
  rw [binary_chart_read]
  unfold evalTrait
  revert h
  rw [parameter_over]
  intro h
  let g := SectionCurve.parameter i φ
  let f := Proj.awayι (graded K 1) (MvPolynomial.X i) (lin K i) one_pos
  change (Scheme.ΓSpecIso (.of S)).hom
    ((g ≫ f).appLE (patch i) ⊤ h
      (Proj.awayToSection (graded K 1) (MvPolynomial.X i) (fraction i F))) = _
  rw [Proj.comp_awayι_appLE_awayToSection]
  change (Scheme.ΓSpecIso (.of S)).hom
    (((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom
      (φ.comp (affineRead K i)))).appTop) (fraction i F)) = _
  rw [← Scheme.ΓSpecIso_inv_naturality,CommRingCat.comp_apply]
  change (Scheme.ΓSpecIso (.of S)).hom
    ((Scheme.ΓSpecIso (.of S)).inv (φ (affineRead K i (fraction i F)))) = _
  rw [read_fraction]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of S)).inv_hom_id _

end
end EPI.Incidence.Coble.TwoWeights.Applications
