import EPIPaperIActualExceptionalLine

/-! The actual linear coordinates on an exceptional divisor dehomogenize the lowest homogeneous piece of any plane equation. -/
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

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom pivot free)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Torsion
open EPI.PolynomialJet EPI.Leading
open EPI.Incidence.Coble.Hypersurface (principal)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

theorem proj_patch (N : Neighborhoods U) :
    inclusion K i ≫ (projective d N j).hom = patch d (N j) i := by
  apply (cancel_epi (pull (single K).toAlgHom)).mp
  rw [← Category.assoc]
  exact standard d N j i

theorem vertical (K : Type u) [Field K] :
    (ExceptionalLine.cut K).comp (PlaneBlowup.restrict 0 0) = ExceptionalLine.cut K := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,restrict_C]
  intro k
  rw [RingHom.comp_apply,restrict_X]
  fin_cases k
  · change ExceptionalLine.cut K (C 0) = ExceptionalLine.cut K (X 0)
    rw [map_zero,map_zero,cut_zero]
  rfl

theorem angular (K : Type u) [Field K] (i : Fin 2) :
    (ExceptionalLine.cut K).comp (PlaneBlowup.restrict i 1) =
      (ProjCoordinates.dehom K i).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,restrict_C,cut_C]
    exact ((ProjCoordinates.dehom K i).commutes c).symm
  intro k
  rw [RingHom.comp_apply,restrict_X]
  change _ = ProjCoordinates.dehom K i (X k)
  rw [ProjCoordinates.dehom_X]
  by_cases h : k = i
  · rw [ite_eq_left h,h,ProjCoordinates.pivot,map_one,map_one]
  rw [ite_eq_right h,cut_one]
  have g : k = i.succAbove 0 := by fin_cases i <;> fin_cases k <;> simp_all
  rw [g,free]

theorem cone_formula {p : K × K} {m : ℕ} {F : Bin K} (b : F ∈ markedIdeal p ^ m) :
    ExceptionalLine.cut K (strict p i m F) =
      ProjCoordinates.dehom K i (top m (shift p F)) := by
  rw [← vertical K,RingHom.comp_apply,restrict_strict i b,← RingHom.comp_apply,angular]
  rfl

end
end EPI.Incidence.Coble.MarkLine
