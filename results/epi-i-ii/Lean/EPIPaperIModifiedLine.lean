import EPIPaperIModifiedDisjointOld

/-! The only marked point on the distinguished line is the first. Its strict transform misses all nine exceptional components of the fast curve. -/
namespace EPI.Incidence.Coble.ModifiedCentre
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
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

open EPI.Incidence.Coble.ModifiedChart EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}

open MvPolynomial

theorem unit_ideal {A : Type u} [CommRing A] {x : A} (h : IsUnit x) :
    Hypersurface.principal x = ⊤ := by
  rw [Hypersurface.principal,BlowCenter.sheaf,Ideal.span_singleton_eq_top.mpr h,Ideal.map_top]
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [ofIdealTop_ideal,Ideal.map_top,ideal_top]
  rfl

theorem le_right {Z : Scheme.{u}} (I J : Z.IdealSheafData) : I * J ≤ J := by
  intro U
  rw [ideal_mul,Pi.mul_apply]
  exact Ideal.mul_le.mpr fun x _ _ y => (J.ideal U).mul_mem_left x y

variable [CharZero K]

omit [CharZero K] in
theorem misses_mark (e : FieldOfDefinition →+* K) (i : Ten) (n : i ≠ 0) :
    FiberEquation.line K ⊔ (markedPoint (specialList e i)).ker = ⊤ := by
  rw [misses_iff,markedPoint,comap_comp]
  have q : (FiberEquation.line K).comap (ProjectiveMarks.front K) =
      Hypersurface.principal (X 0 : Bin K) := by
    rw [FiberEquation.line,FiberEquation.read,affine,aeval_X]
    rfl
  rw [q,atMark,Hypersurface.pull,eval_X]
  exact unit_ideal (isUnit_iff_ne_zero.mpr (coordinate_ne e i n))

theorem line_separate (d : Separated (specialList e)) (i : Ten) (n : i ≠ 0) :
    oldLine e ⊔ ExceptionalWeight.point (specialList e) i = ⊤ := by
  have a := congrArg (fun J => Scheme.IdealSheafData.comap J (down (specialList e))) (misses_mark e i n)
  rw [comap_sup,comap_top,line_factor d] at a
  exact top_unique (a.ge.trans (sup_le_sup (le_right _ _) le_rfl))

end
end EPI.Incidence.Coble.ModifiedCentre
