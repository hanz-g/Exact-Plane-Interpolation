import EPIPaperIActualTangentCone

/-! Over a chart the zero of a nonzero linear form is its honest rational section, with multiplicity one. -/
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

def valueAt (a : K) : SpecOf K ⟶ SpecOf (Polynomial K) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

theorem valueAt_ker (a : K) :
    (valueAt a).ker = Hypersurface.principal (Polynomial.X - Polynomial.C a) := by
  rw [valueAt,Scheme.Hom.ker_Spec_map,CommRingCat.hom_ofHom,Polynomial.ker_evalRingHom]
  rfl

def rationalAt (i : Fin 2) (a : K) : SpecOf K ⟶ space K 1 :=
  valueAt a ≫ ProjCoordinates.standard K i

theorem rational_base (a : K) : rationalAt i a ≫ ProjCoordinates.ground K 1 = 𝟙 _ := by
  rw [rationalAt,Category.assoc,ProjCoordinates.standard_base,valueAt,LineScheme.structureMap,
    ← Spec.map_comp,← CommRingCat.ofHom_comp]
  have e : (Polynomial.evalRingHom a).comp (algebraMap K (Polynomial K)) = RingHom.id K :=
    RingHom.ext (fun x => Polynomial.eval_C)
  rw [e,CommRingCat.ofHom_id,Spec.map_id]

instance rational_closed (a : K) : IsClosedImmersion (rationalAt i a) := by
  have : IsClosedImmersion (rationalAt i a ≫ ProjCoordinates.ground K 1) := by
    rw [rational_base];infer_instance
  exact IsClosedImmersion.of_comp _ (ProjCoordinates.ground K 1)

theorem linear_patch (u : Fin 2 → K) (i : Fin 2) :
    (linear u).comap (ProjCoordinates.standard K i) =
      Hypersurface.principal (single K (ProjCoordinates.dehom K i (vanishAt u))) := by
  rw [linear,ProjCoordinates.standard,comap_comp,Hypersurface.restrict,
    Hypersurface.localIdeal,LineScheme.pull,Hypersurface.pull]
  rfl

theorem linear_eq (i : Fin 2) (h : u i ≠ 0) :
    (linear u).comap (ProjCoordinates.standard K i) = (valueAt (u i.rev / u i)).ker := by
  rw [linear_patch,valueAt_ker,vanishAt]
  have m (a : K) : single K (ProjCoordinates.dehom K i (C a)) = Polynomial.C a :=
    (congrArg (single K) ((ProjCoordinates.dehom K i).commutes a)).trans ((single K).commutes a)
  rw [map_sub,map_mul,map_mul,map_sub,map_mul,map_mul,m,m,
    ProjCoordinates.dehom_X,ProjCoordinates.dehom_X]
  symm
  have H := (isUnit_iff_ne_zero.mpr h).map (Polynomial.C : K →+* Polynomial K)
  have t : Polynomial.C (u i) * Polynomial.C (u i.rev / u i) = Polynomial.C (u i.rev) := by
    rw [← map_mul,mul_div_cancel₀ _ h]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl|rfl
  · apply Hypersurface.same H.neg
    simp only [ProjCoordinates.pivot,ProjCoordinates.single_zero,map_one,mul_one]
    rw [show (0 : Fin 2).rev = 1 from rfl] at t ⊢
    linear_combination -t
  apply Hypersurface.same H
  simp only [ProjCoordinates.pivot,ProjCoordinates.single_one,map_one,mul_one]
  rw [show (1 : Fin 2).rev = 0 from rfl] at t ⊢
  linear_combination t

end
end EPI.Incidence.Coble.MarkLine
