import EPIPaperILinearSupport
import EPIPaperILinearPoint

/-! The linear divisor of any nonzero binary direction is globally the kernel of an explicit closed rational section. -/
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

variable {u w : Fin 2 → K}

theorem section_ideal (i : Fin 2) (h : u i ≠ 0) :
    linear u = (rationalAt i (u i.rev / u i)).ker := by
  let a := u i.rev / u i
  have c : IsClosedImmersion (valueAt a ≫ ProjCoordinates.standard K i) := rational_closed i a
  apply on_one_open (ProjCoordinates.standard K i)
  · rw [linear_eq i h,rationalAt,pull_kernel]
  · change _ ⊆ ((ProjCoordinates.standard K i).opensRange : Set (space K 1))
    rw [ProjCoordinates.standard_range]
    exact linear_support i h
  rw [Scheme.Hom.support_ker,(rationalAt i _).isClosedEmbedding.isClosed_range.closure_eq]
  rintro _ ⟨y,rfl⟩
  exact ⟨valueAt a y,rfl⟩

theorem evaluation (i : Fin 2) (a : K) (w : Fin 2 → K) :
    (linear w).comap (rationalAt i a) = Hypersurface.principal (wedge (ray i a) w) := by
  rw [rationalAt,comap_comp,linear_patch,valueAt,Hypersurface.pull]
  have m (b : K) : single K (ProjCoordinates.dehom K i (C b)) = Polynomial.C b :=
    (congrArg (single K) ((ProjCoordinates.dehom K i).commutes b)).trans ((single K).commutes b)
  rw [vanishAt,map_sub,map_mul,map_mul,map_sub,map_mul,map_mul,m,m,ProjCoordinates.dehom_X,
    ProjCoordinates.dehom_X]
  congr 1
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl|rfl <;>
    simp only [ProjCoordinates.pivot,ProjCoordinates.single_zero,ProjCoordinates.single_one,
      wedge,PlaneBlowup.ray,map_one,map_mul,map_sub,Polynomial.coe_evalRingHom,Polynomial.eval_C,
      Polynomial.eval_X,ite_true,Fin.zero_ne_one,show (1 : Fin 2) ≠ 0 by decide,ite_false,mul_one,one_mul] <;> ring

end
end EPI.Incidence.Coble.MarkLine
