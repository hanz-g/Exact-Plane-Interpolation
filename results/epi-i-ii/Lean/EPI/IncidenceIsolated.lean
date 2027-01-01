import EPI.IncidenceLifting
import Mathlib.RingTheory.Unramified.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! An invertible diagonal slope proves formal unramifiedness of the coordinate field directly. The very same secant identity also handles nilpotent thickenings. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

variable {ι R S : Type*} [CommRing R] [CommRing S]
  [Fintype ι] [DecidableEq ι] {F : Equations ι}

theorem det_map (f : R →+* S) (F : Equations ι) (x y : ι → R) :
    f (slope F x y).det = (slope F (f ∘ x) (f ∘ y)).det := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply,slope_map]

omit [Fintype ι] [DecidableEq ι] in
theorem solution_map {x : ι → R} (h : value F x = 0) (f : R →+* S) :
    value F (f ∘ x) = 0 := by
  rw [← value_map,h]
  exact funext fun _ => map_zero f

theorem det_unit_map {x : ι → R} (h : IsUnit (slope F x x).det) (f : R →+* S) :
    IsUnit (slope F (f ∘ x) (f ∘ x)).det := by
  rw [← det_map]
  exact h.map _

/-- Two zeroes coinciding modulo a nilpotent ideal coincide as soon
as the determinant is a unit at the first. -/
theorem nilpotent_unique {x y : ι → R} (u : value F x = 0) (v : value F y = 0)
    (d : IsUnit (slope F x x).det) {I : Ideal R} (a : IsNilpotent I)
    (h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ y) : x = y := by
  have t : IsUnit (slope F x y).det := by
    rw [← a.isUnit_quotient_mk_iff,det_map,← h]
    exact det_unit_map d _
  apply sub_eq_zero.mp
  apply Matrix.mulVec_injective_of_isUnit ((slope F x y).isUnit_iff_isUnit_det.mpr t)
  rw [slope_mul,u,v,sub_self,mulVec_zero]

variable {L : Type*} [Field L] (K : Type*) [Field K] [Algebra K L]

abbrev coordField (x : ι → L) := IntermediateField.adjoin K (Set.range x)

def restricted (x : ι → L) (i : ι) : coordField K x :=
  ⟨x i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩

variable {x : ι → L}

omit [Fintype ι] [DecidableEq ι] in
theorem restricted_solves (h : value F x = 0) : value F (restricted K x) = 0 := by
  let a := algebraMap (coordField K x) L
  have u := value_map a F (restricted K x)
  change a ∘ value F (restricted K x) = value F x at u
  rw [h] at u
  funext i
  apply a.injective
  exact (congrFun u i).trans (map_zero a).symm

theorem restricted_unit (h : IsUnit (slope F x x).det) :
    IsUnit (slope F (restricted K x) (restricted K x)).det := by
  rw [isUnit_iff_ne_zero]
  let a := algebraMap (coordField K x) L
  intro e
  have b := congrArg a e
  rw [det_map,map_zero] at b
  exact h.ne_zero b

theorem isolated (v : value F x = 0) (d : IsUnit (slope F x x).det) :
    Algebra.FormallyUnramified K (coordField K x) := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I h f g e
  have a : f ∘ restricted K x = g ∘ restricted K x := by
    apply nilpotent_unique (solution_map (restricted_solves K v) f.toRingHom)
      (solution_map (restricted_solves K v) g.toRingHom)
      (det_unit_map (restricted_unit K d) f.toRingHom) (I:=I) ⟨2,h⟩
    exact funext fun i => DFunLike.congr_fun e (restricted K x i)
  apply IntermediateField.algHom_ext_of_eq_adjoin K (s:=Set.range x) rfl
  rintro _ ⟨i,rfl⟩
  exact congrFun a i

theorem separable (v : value F x = 0) (d : IsUnit (slope F x x).det) :
    Algebra.IsSeparable K (coordField K x) := by
  let : Algebra.EssFiniteType K (coordField K x) := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
  let := isolated K v d
  exact Algebra.FormallyUnramified.isSeparable K _

end
end EPI.Incidence
