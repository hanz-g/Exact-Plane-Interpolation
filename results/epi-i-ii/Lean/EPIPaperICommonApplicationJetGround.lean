import EPIPaperIScalarReadAffineBase

/-! The marked dual points are morphisms over the dual-number structure map of the fixed field. -/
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
local notation "inK" => TrivSqZeroExt.inlHom K K

open EPI.Incidence.Coble.SlowContacts (endVector)
variable [CharZero K]

open EPI.Incidence.Marked (opens)


theorem nodeJet_ground (b : Bool) : nodeJet e b ≫ ProjCoordinates.ground K 1 =
    ofRing inK := by
  rw [nodeJet,binarySample,Category.assoc,ProjCoordinates.inclusion_base,Copies.projection,
    ofRing,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have a : (eval₂Hom inK ![nodeCoordinate e b]).comp (algebraMap K (MvPolynomial (Fin 1) K)) = inK := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply,MvPolynomial.algebraMap_eq,eval₂Hom_C]
  rw [a]

end
end EPI.Incidence.Coble.TwoWeights.Applications
