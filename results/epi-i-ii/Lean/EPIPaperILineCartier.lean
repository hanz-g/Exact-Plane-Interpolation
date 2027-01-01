import EPIPaperICentreOnLine

/-! Blowing up the plane does not change the coordinate line because its scheme-theoretic base locus is a single Cartier point. -/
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

theorem point_cartier (i : Fin 2) (a : K) :
    (MarkLine.rationalAt i a).ker.IsEffectiveCartier := by
  let p := MarkLine.rationalAt i a
  apply isEffectiveCartier_of_forall_exists_isOpenImmersion
  intro x
  by_cases t : x ∈ p.ker.support
  · have b : x ∈ (p.ker.support : Set (space K 1)) := t
    rw [Scheme.Hom.support_ker,p.isClosedEmbedding.isClosed_range.closure_eq] at b
    obtain ⟨y,rfl⟩ := b
    refine ⟨_,ProjCoordinates.standard K i,inferInstance,⟨MarkLine.valueAt a y,rfl⟩,?_⟩
    have : IsClosedImmersion (MarkLine.valueAt a ≫ ProjCoordinates.standard K i) :=
      MarkLine.rational_closed i a
    rw [MarkLine.rationalAt,pull_kernel,MarkLine.valueAt_ker,Hypersurface.principal,
      BlowCenter.sheaf,Ideal.map_span,Set.image_singleton]
    exact isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
      (IsSMulRegular.of_ne_zero (Polynomial.X_sub_C_ne_zero a))
  let O : (space K 1).Opens := p.ker.support.compl
  refine ⟨_,O.ι,inferInstance,⟨⟨x,t⟩,rfl⟩,?_⟩
  have l : p.ker.comap O.ι = ⊤ := (comap_eq_top_iff _ _).mpr (top_unique (fun y _ => y.2))
  rw [l]
  exact isEffectiveCartier_top _

variable (d : Separated (specialList e))

include d in
theorem coordinate_cut :
    (centre (specialList e)).comap (coordinate K) = (MarkLine.rationalAt 0 (0 : K)).ker := by
  have r := congrArg (fun I => Scheme.IdealSheafData.comap I (coordinate K)) (intersection d)
  rw [comap_sup,← coordinate_kernel,Scheme.Hom.comap_ker_self,sup_bot_eq,← origin_on,pull_kernel] at r
  exact r

include d in
theorem line_cartier : ((centre (specialList e)).comap (embed K)).IsEffectiveCartier := by
  have w : ((centre (specialList e)).comap (coordinate K)).IsEffectiveCartier := by
    rw [coordinate_cut d]
    exact point_cartier _ _
  have h := w.comap (model K).inv
  rw [← comap_comp,coordinate,Iso.inv_hom_id_assoc] at h
  exact h

end
end EPI.Incidence.Coble.StrictLine
