import EPIPaperIPlaneLineIso

/-! The whole marked center on the coordinate line is just the first mark, including its scheme structure. -/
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

open EPI.Incidence.Coble.Cusp
theorem origin_on (e : FieldOfDefinition →+* K) :
    MarkLine.rationalAt 0 (0 : K) ≫ coordinate K = markedPoint (specialList e 0) := by
  rw [MarkLine.rationalAt,Category.assoc,coordinate_chart,← Category.assoc,MarkLine.valueAt,
    LineScheme.pull,← Spec.map_comp,← CommRingCat.ofHom_comp]
  have h : (Polynomial.evalRingHom (0 : K)).comp (send K 0).toRingHom =
      MvPolynomial.eval (specialList e 0) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,eval_C]
      change Polynomial.eval 0 (send K 0 (algebraMap K (Polys K) c)) = _
      rw [AlgHom.commutes]
      exact Polynomial.eval_C
    intro i
    rw [RingHom.comp_apply,eval_X,specialList,first_site]
    change Polynomial.eval 0 (send K 0 (X i)) = _
    rw [send_X]
    fin_cases i <;> simp [markCoordinate]
    rfl
  rw [h];rfl

theorem line_through (e : FieldOfDefinition →+* K) :
    FiberEquation.line K ≤ (markedPoint (specialList e 0)).ker := by
  rw [← origin_on,← coordinate_kernel,Scheme.Hom.ker_comp,le_map_iff_comap_le,
    Scheme.Hom.comap_ker_self]
  exact bot_le

theorem intersection (d : Separated (specialList e)) :
    centre (specialList e) ⊔ FiberEquation.line K = (markedPoint (specialList e 0)).ker := by
  let L := chooseAll d 0
  have h : ((markedPoint (specialList e 0)).ker.support : Set (ProjectiveMarks.Plane K)) ⊆
      Set.range (around L) := by
    rw [Scheme.Hom.support_ker,(markedPoint _).isClosedEmbedding.isClosed_range.closure_eq]
    rintro _ ⟨x,rfl⟩
    exact (hits_iff L x).mpr rfl
  refine MarkLine.on_one_open (around L) ?_ ?_ h
  · have r : (markedPoint (specialList e 0)).ker.comap (around L) =
        (centre (specialList e)).comap (around L) := by
      have : IsClosedImmersion (atMark (specialList e 0) ≫ ProjectiveMarks.front K) :=
        ProjectiveMarks.closed_point _
      rw [markedPoint,around,comap_comp,pull_kernel]
      exact single_formula d L
    rw [comap_sup,← r,← comap_sup,sup_eq_left.mpr (line_through e)]
  intro x m
  rw [support_sup] at m
  have b : x ∈ ((centre (specialList e)).support : Set (ProjectiveMarks.Plane K)) := m.1
  rw [ProjectiveMarks.support d,Set.mem_iUnion] at b
  obtain ⟨j,b⟩ := b
  have l : x ∈ ((markedPoint (specialList e j)).ker.support : Set (ProjectiveMarks.Plane K)) := by
    rw [Scheme.Hom.support_ker]
    exact subset_closure b
  by_cases n : j = 0
  · subst j
    exact h l
  have w : x ∈ (FiberEquation.line K ⊔ (markedPoint (specialList e j)).ker).support := by
    rw [support_sup]; exact ⟨m.2,l⟩
  rw [ModifiedCentre.misses_mark e j n,support_top] at w
  exact w.elim

end
end EPI.Incidence.Coble.StrictLine
