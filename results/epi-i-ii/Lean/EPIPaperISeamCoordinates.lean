import EPIPaperIDisjointSeamCuts
import EPIPaperINodeGraph

/-! Recover actual affine evaluation maps in the line and exceptional windows from the points on the projective seam. -/
namespace EPI.Incidence.Coble.OldNodes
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

open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Leading EPI.PolynomialJet
open EPI.Incidence.Coble.FiberEquation (center)
open EPI.Incidence.Coble.MarkLine (directionMap linear)

variable {z : Fin 2 → K}

theorem read_line (a : K) :
    MarkLine.valueAt a ≫ pull (StrictLine.send K 1) = atMark ![a,0] := by
  rw [MarkLine.valueAt,LineScheme.pull,atMark,← Spec.map_comp,← CommRingCat.ofHom_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,eval_C]
    change Polynomial.eval a (StrictLine.send K 1 (algebraMap K (Polys K) c)) = _
    rw [AlgHom.commutes]
    exact Polynomial.eval_C
  intro i
  rw [RingHom.comp_apply,eval_X]
  change Polynomial.eval a (StrictLine.send K 1 (X i)) = _
  rw [StrictLine.send_X]
  fin_cases i <;> simp

theorem read_direction (h : z 0 = 0) :
    MarkLine.valueAt (z 1) ≫ pull (single K).toAlgHom ≫ zeroLine K = atMark z := by
  rw [MarkLine.valueAt,LineScheme.pull,zeroLine,atMark,← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  congr 2
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,RingHom.comp_apply,cut_C,eval_C]
    change Polynomial.eval _ (single K (algebraMap K (Linear K) c)) = _
    rw [AlgEquiv.commutes]
    exact Polynomial.eval_C
  intro i
  rw [RingHom.comp_apply,RingHom.comp_apply,eval_X]
  change Polynomial.eval _ (single K (ExceptionalLine.cut K (X i))) = _
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl|rfl
  · rw [cut_zero,map_zero,Polynomial.eval_zero,h]
  rw [cut_one,ProjCoordinates.single_X,Polynomial.eval_X]

variable (d : Separated (specialList e))

def OnRay (p : SpecOf K ⟶ BlowBase.central e) (j : Ten) (i : Fin 2) (z : Fin 2 → K) :=
  ∃ f : SpecOf K ⟶ SpecOf (RingOf (chooseAll d j) i),
    f ≫ within (chooseAll d j) i = atMark z ∧ f ≫ RadialChart.entry d (chooseAll d j) i = p

theorem on_ray (j : Ten) (i : Fin 2) (h : z 0 = 0) :
    OnRay d (MarkLine.rationalAt i (z 1) ≫ exceptional d j) j i z := by
  refine ⟨MarkLine.valueAt (z 1) ≫ pull (single K).toAlgHom ≫ inside (chooseAll d j) i,?_,?_⟩
  · rw [Category.assoc,Category.assoc,inside_within,read_direction h]
  rw [MarkLine.rationalAt,exceptional,directionMap,Category.assoc,Category.assoc,
    Category.assoc,← Category.assoc (ProjCoordinates.standard K i),MarkLine.standard,
    MarkLine.affinePart,Category.assoc,MarkLine.patch_incl]

end
end EPI.Incidence.Coble.OldNodes
