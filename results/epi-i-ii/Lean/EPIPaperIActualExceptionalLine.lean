import EPIPaperIExceptionalPunctured

/-! Every individual exceptional component is a projective line over K, compatibly with its original affine charts and the radial equations. -/
namespace EPI.Incidence.Coble.MarkLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing
variable {U : Ten → Fin 2 → K} {j : Ten}
variable (d : Separated U) (L : ProjectiveMarks.Window U j) (i : Fin 2)

open EPI.Incidence.Coble.ProjCoordinates (single single_X)
open EPI.Incidence.Coble.LineScheme (pull opposite)

variable (N : Neighborhoods U) (j : Ten)
theorem union_of_two {X : Scheme.{u}} (f : Fin 2 → X.Opens) (c : ∀ x, ∃ i, x ∈ f i) :
    f 0 ⊔ f 1 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨k,h⟩ := c x
  fin_cases k
  · exact Or.inl h
  exact Or.inr h

theorem joint :
    (affinePart d (N j) 0).opensRange ⊔ (affinePart d (N j) 1).opensRange = ⊤ := by
  unfold affinePart
  rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Hom.opensRange_comp_of_isIso]
  exact union_of_two (fun k => (patch d (N j) k).opensRange) (cover (j:=j) d N)

def fromLine : LineScheme.line K ⟶ Curve U j :=
  pushout.desc _ _ (transition d (N j))

instance fromLine_iso : IsIso (fromLine d N j) :=
  Scheme.isIso_pushout_desc _ _ _ _ (square_affine d (N j)) (joint d N j)

theorem fromLine_chart (i : Fin 2) :
    LineScheme.chart K i ≫ fromLine d N j = affinePart d (N j) i := by
  fin_cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

theorem fromLine_base :
    fromLine d N j ≫ incl U j ≫ family U = LineScheme.base K := by
  have h (i : Fin 2) : LineScheme.chart K i ≫ fromLine d N j ≫ incl U j ≫ family U =
      LineScheme.chart K i ≫ LineScheme.base K := by
    rw [← Category.assoc,fromLine_chart,affinePart,Category.assoc,patch_base,LineScheme.chart_structure]
    exact LineScheme.over_field (single K).toAlgHom
  exact pushout.hom_ext (h 0) (h 1)

def projective : ProjCoordinates.space K 1 ≅ Curve U j :=
  (asIso (ProjCoordinates.canonical K)).symm ≪≫ asIso (fromLine d N j)

theorem ground :
    (projective d N j).hom ≫ incl U j ≫ family U = ProjCoordinates.ground K 1 := by
  change (inv (ProjCoordinates.canonical K) ≫ fromLine d N j) ≫ _ = _
  rw [Category.assoc,fromLine_base,← ProjCoordinates.canonical_ground,IsIso.inv_hom_id_assoc]

theorem standard (i : Fin 2) :
    ProjCoordinates.standard K i ≫ (projective d N j).hom = affinePart d (N j) i := by
  change _ ≫ inv (ProjCoordinates.canonical K) ≫ fromLine d N j = _
  rw [← ProjCoordinates.canonical_chart,Category.assoc,IsIso.hom_inv_id_assoc,fromLine_chart]

end
end EPI.Incidence.Coble.MarkLine
