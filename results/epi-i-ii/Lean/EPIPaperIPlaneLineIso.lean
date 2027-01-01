import EPIPaperIPlaneLineTransition

/-! The coordinate line as a closed projective line over K, with both affine parametrizations fixed. -/
namespace EPI.Incidence.Coble.StrictLine
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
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

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

variable (K : Type u) [Field K]
def joinParts : LineScheme.line K ⟶ Line K :=
  pushout.desc _ _ (transition K)

instance join_iso : IsIso (joinParts K) :=
  Scheme.isIso_pushout_desc _ _ _ _ (cartesian K) (parts K)

theorem join_chart (i : Fin 2) : LineScheme.chart K i ≫ joinParts K = part K i := by
  fin_cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

theorem join_base : joinParts K ≫ embed K ≫ ProjectiveMarks.base K = LineScheme.base K := by
  have h (i : Fin 2) : LineScheme.chart K i ≫ joinParts K ≫ embed K ≫ ProjectiveMarks.base K =
      LineScheme.chart K i ≫ LineScheme.base K := by
    rw [← Category.assoc,join_chart,part_base,LineScheme.chart_structure]
  exact pushout.hom_ext (h 0) (h 1)

def model : space K 1 ≅ Line K :=
  (asIso (ProjCoordinates.canonical K)).symm ≪≫ asIso (joinParts K)

theorem standard (i : Fin 2) : ProjCoordinates.standard K i ≫ (model K).hom = part K i := by
  change _ ≫ inv (ProjCoordinates.canonical K) ≫ joinParts K = _
  rw [← ProjCoordinates.canonical_chart,Category.assoc,IsIso.hom_inv_id_assoc,join_chart]

def coordinate := (model K).hom ≫ embed K
instance coordinate_closed : IsClosedImmersion (coordinate K) := by unfold coordinate;infer_instance

theorem coordinate_kernel : (coordinate K).ker = FiberEquation.line K := by
  rw [coordinate,Scheme.Hom.ker_comp_of_isIso,embed,ker_subschemeι]

theorem coordinate_ground :
    coordinate K ≫ ProjectiveMarks.base K = ProjCoordinates.ground K 1 := by
  change ((inv (ProjCoordinates.canonical K) ≫ joinParts K) ≫ embed K) ≫ _ = _
  rw [Category.assoc,Category.assoc,join_base,← ProjCoordinates.canonical_ground,IsIso.inv_hom_id_assoc]

theorem coordinate_chart (i : Fin 2) : ProjCoordinates.standard K i ≫ coordinate K =
    pull (send K i) ≫ inclusion K (atEnd i) := by
  rw [coordinate,← Category.assoc,standard,part_embed]

end
end EPI.Incidence.Coble.StrictLine
