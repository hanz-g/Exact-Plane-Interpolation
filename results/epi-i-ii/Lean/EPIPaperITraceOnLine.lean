import EPIPaperIActualStrictLine

/-! Restriction to the embedded projective line is the same trace homomorphism that occurs in the sextic calculation. -/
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

open EPI.Incidence.Coble.ProjCoordinates (single)
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve

theorem read_trace (K : Type u) [Field K] (i : Fin 2) :
    (send K i).comp (ProjCoordinates.dehom K (atEnd i)) =
      ((single K).toAlgHom.comp (ProjCoordinates.dehom K i)).comp Image.trace := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [AlgHom.comp_apply,ProjCoordinates.dehom_X,AlgHom.comp_apply,Image.trace,aeval_X,
    AlgHom.comp_apply]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl|rfl
  · rw [first_coords]
    fin_cases j <;> simp [ProjCoordinates.dehom_X,ProjCoordinates.pivot,ProjCoordinates.single_zero]
  rw [last_coords]
  fin_cases j <;> simp [ProjCoordinates.dehom_X,ProjCoordinates.pivot,ProjCoordinates.single_one]

theorem pull_trace {F : H 3 K} {n : ℕ} (a : F.IsHomogeneous n) :
    (Hypersurface.ideal a).comap (coordinate K) = Hypersurface.ideal (Image.trace_hom a) := by
  apply Hypersurface.unique
  intro i
  apply comap_injective_of_isIso (pull (single K).toAlgHom)
  have t : pull (single K).toAlgHom ≫ inclusion K i = ProjCoordinates.standard K i := rfl
  dsimp only
  rw [← comap_comp,t,← comap_comp,coordinate_chart,comap_comp,Hypersurface.restrict]
  unfold Hypersurface.localIdeal LineScheme.pull
  rw [Hypersurface.pull,Hypersurface.pull]
  exact congrArg Hypersurface.principal (DFunLike.congr_fun (read_trace K i) F)

theorem marked_origin (K : Type u) [Field K] :
    Hypersurface.ideal (isHomogeneous_X K (1 : Fin 2)) =
      (MarkLine.rationalAt 0 (0 : K)).ker := by
  have q := MarkLine.section_ideal (u:=![-1,0]) (K:=K) 0 (by exact neg_ne_zero.mpr one_ne_zero)
  have a : vanishAt (![-1,0] : Fin 2 → K) = X 1 := by simp [vanishAt]
  have b : (![-1,0] : Fin 2 → K) (0 : Fin 2).rev / (-1) = 0 := by
    change (0 : K) / (-1) = 0
    rw [zero_div]
  change MarkLine.linear (![-1,0] : Fin 2 → K) =
    (MarkLine.rationalAt 0 ((![-1,0] : Fin 2 → K) (0 : Fin 2).rev / (-1))).ker at q
  rw [b] at q
  rw [← q]
  apply Hypersurface.unique
  intro i
  rw [Hypersurface.restrict,a]

end
end EPI.Incidence.Coble.StrictLine
