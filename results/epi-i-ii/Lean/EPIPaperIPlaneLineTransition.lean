import EPIPaperIPlaneLineCover

/-! Identify the two actual charts with the two affine pieces of the ordinary projective-line gluing. -/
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

theorem first_coords (j : Fin 3) :
    send K 0 (ProjCoordinates.coords K (atEnd 0) j) = ![1,0,Polynomial.X] j := by
  fin_cases j
  · exact (congrArg (send K 0) (ProjCoordinates.pivot K (0 : Fin 3))).trans (map_one _)
  · exact (congrArg (send K 0) (middle K 0)).trans (send_X _ _ _)
  exact (congrArg (send K 0) (ProjCoordinates.free K (0 : Fin 3) 1)).trans (send_X _ _ _)

theorem last_coords (j : Fin 3) :
    send K 1 (ProjCoordinates.coords K (atEnd 1) j) = ![Polynomial.X,0,1] j := by
  fin_cases j
  · exact (congrArg (send K 1) (ProjCoordinates.free K (2 : Fin 3) 0)).trans (send_X _ _ _)
  · exact (congrArg (send K 1) (middle K 1)).trans (send_X _ _ _)
  exact (congrArg (send K 1) (ProjCoordinates.pivot K (2 : Fin 3))).trans (map_one _)

theorem transition : pull (LineScheme.inc K) ≫ part K 0 = pull (opposite K) ≫ part K 1 := by
  rw [← cancel_mono (embed K),Category.assoc,Category.assoc,part_embed,part_embed,
    ← Category.assoc,← Category.assoc,← LineScheme.pull_comp,← LineScheme.pull_comp]
  apply (ProjCoordinates.proportional (atEnd 0) ((LineScheme.inc K).comp (send K 0)) (atEnd 1)
    ((opposite K).comp (send K 1))).mpr
  refine ⟨(LineScheme.opposite_unit K).unit,fun j => ?_⟩
  change opposite K (send K 1 (ProjCoordinates.coords K (atEnd 1) j)) =
    opposite K Polynomial.X * LineScheme.inc K (send K 0 (ProjCoordinates.coords K (atEnd 0) j))
  rw [first_coords,last_coords]
  fin_cases j <;> simp [LineScheme.opposite_X]
  rw [mul_comm,LineScheme.inverse]

theorem punctured :
    part K 0 ⁻¹ᵁ (part K 1).opensRange = (pull (LineScheme.inc K)).opensRange := by
  have a : part K 0 ⁻¹ᵁ (part K 1).opensRange =
      (part K 0 ≫ embed K) ⁻¹ᵁ (inclusion K (atEnd 1)).opensRange := by
    ext x
    change part K 0 x ∈ Set.range (part K 1) ↔ _
    rw [part_range];rfl
  have t : (pull (LineScheme.inc K)).opensRange =
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) :=
    Scheme.Hom.opensRange_localizationAway (R:=CommRingCat.of (Polynomial K)) Polynomial.X
  rw [a,part_embed,Scheme.Hom.comp_preimage,ProjCoordinates.preimage,t]
  ext x
  change send K 0 (ProjCoordinates.coords K (atEnd 0) (atEnd 1)) ∉ x.asIdeal ↔ _
  rw [first_coords];rfl

theorem cartesian : IsPullback (pull (LineScheme.inc K)) (pull (opposite K))
    (part K 0) (part K 1) :=
  (IsOpenImmersion.isPullback _ _ _ _ (transition K) (punctured K)).flip

end
end EPI.Incidence.Coble.StrictLine
