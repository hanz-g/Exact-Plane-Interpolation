import EPIPaperIAffineCoordinateLine

/-! The subscheme cut by the middle coordinate is covered by its two actual affine axes. -/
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

abbrev Line (K : Type u) [Field K] := (FiberEquation.line K).subscheme
abbrev embed (K : Type u) [Field K] := (FiberEquation.line K).subschemeι
def atEnd : Fin 2 → Fin 3 := ![0,2]

variable (K : Type u) [Field K] (i : Fin 2)

theorem middle : ProjCoordinates.coords K (atEnd i) 1 = X i := by
  fin_cases i
  · exact ProjCoordinates.free K (0 : Fin 3) 0
  exact ProjCoordinates.free K (2 : Fin 3) 1

theorem middle_ideal :
    (embed K).ker.comap (inclusion K (atEnd i)) = (pull (send K i)).ker := by
  rw [embed,ker_subschemeι,FiberEquation.line,Hypersurface.restrict,
    Hypersurface.localIdeal,Hypersurface.equation,ProjCoordinates.dehom_X,middle,send_ideal]

def part : SpecOf (Polynomial K) ⟶ Line K := overlay _ _ _ (middle_ideal K i)

instance part_open : IsOpenImmersion (part K i) := by unfold part;infer_instance

theorem part_embed : part K i ≫ embed K = pull (send K i) ≫ inclusion K (atEnd i) :=
  overlay_fac _ _ _ _

theorem part_range : Set.range (part K i) = embed K ⁻¹' Set.range (inclusion K (atEnd i)) :=
  overlay_range _ _ _ _

theorem part_base : part K i ≫ embed K ≫ ProjectiveMarks.base K =
    LineScheme.structureMap K (Polynomial K) := by
  rw [← Category.assoc,part_embed,Category.assoc,ProjectiveMarks.base,ProjCoordinates.inclusion_base]
  exact LineScheme.over_field (send K i)

theorem not_middle (x : Line K) : embed K x ∉ Set.range (inclusion K (1 : Fin 3)) := by
  have a : embed K x ∈ (FiberEquation.line K).support :=
    (FiberEquation.line K).range_subschemeι.le (Set.mem_range_self x)
  rintro ⟨y,h⟩
  have b : y ∈ ((FiberEquation.line K).comap (inclusion K (1 : Fin 3))).support := by
    rw [support_comap]
    rw [← h] at a
    exact a
  rw [FiberEquation.line,Hypersurface.restrict,Hypersurface.localIdeal,Hypersurface.equation,
    ProjCoordinates.dehom_pivot,ModifiedCentre.unit_ideal isUnit_one,support_top] at b
  exact b

theorem parts : (part K 0).opensRange ⊔ (part K 1).opensRange = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i,w⟩ := ProjCoordinates.covered (embed K x)
  fin_cases i
  · left
    change x ∈ Set.range (part K 0)
    rw [part_range];exact w
  · exact (not_middle K x w).elim
  right
  change x ∈ Set.range (part K 1)
  rw [part_range];exact w

end
end EPI.Incidence.Coble.StrictLine
