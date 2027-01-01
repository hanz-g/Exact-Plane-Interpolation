import EPI.IncidenceLifting
import Mathlib.Algebra.DualNumber

/-! The diagonal slope is the derivative on the nose. Evaluating the original equations in the dual numbers realizes every infinitesimal target. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

variable {ι R : Type*} [CommRing R]

abbrev D (R : Type*) [CommRing R] := TrivSqZeroExt R R

def jet (x u : R) : D R := ⟨x,u⟩
def eps (u : R) : D R := jet 0 u
def vary (x u : ι → R) (i : ι) := jet (x i) (u i)

@[simp] theorem jet_fst (x u : R) : (jet x u).fst = x := rfl
@[simp] theorem jet_snd (x u : R) : (jet x u).snd = u := rfl
@[simp] theorem jet_zero : jet (0:R) 0 = 0 := rfl

theorem jet_mul (x u y v : R) : jet x u * jet y v = jet (x*y) (x*v+y*u) := by
  refine TrivSqZeroExt.ext rfl ?_
  change x*v+u*y = _
  rw [mul_comm u y,jet_snd]

theorem scale_eps (x : D R) (u : R) : x * eps u = eps (x.fst*u) := by
  apply TrivSqZeroExt.ext
  · exact mul_zero _
  change x.fst*u+x.snd*0 = x.fst*u
  rw [mul_zero,add_zero]

theorem scalar_eps {a b : R} : eps a = eps b ↔ a=b :=
  ⟨fun h => congrArg TrivSqZeroExt.snd h,fun h => congrArg eps h⟩

variable [Fintype ι] [DecidableEq ι]

theorem Term.jet (x u : ι → R) (t : Term ι) :
    atPoint (vary x u) t = Incidence.jet (atPoint x t) (∑ j, delta x x j t * u j) := by
  induction t with
  | num n =>
    simp only [delta,zero_mul,sum_const_zero,atPoint]
    rfl
  | var i =>
    simp only [delta,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,atPoint]
    rfl
  | plus a b l r =>
    simp only [atPoint,l,r,delta,add_mul,sum_add_distrib]
    rfl
  | minus a b l r =>
    simp only [atPoint,l,r,delta,sub_mul,sum_sub_distrib]
    rfl
  | times a b l r =>
    simp only [atPoint,l,r,jet_mul,delta,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem linearize (F : Equations ι) (x u : ι → R) :
    value F (vary x u) = vary (value F x) (slope F x x *ᵥ u) :=
  funext fun i => Term.jet x u (F i)

theorem prescribe {F : Equations ι} {x : ι → R} (a : value F x = 0)
    (d : IsUnit (slope F x x).det) (y : ι → R) :
    ∃! u, value F (vary x u) = eps ∘ y := by
  obtain ⟨B,h,_⟩ := isUnit_iff_exists.mp ((slope F x x).isUnit_iff_isUnit_det.mpr d)
  have e : slope F x x *ᵥ (B *ᵥ y) = y := by rw [mulVec_mulVec,h,one_mulVec]
  refine ⟨B *ᵥ y,?_,?_⟩
  · change value F (vary x (B *ᵥ y)) = _
    rw [linearize,a,e]
    rfl
  intro z v
  rw [linearize,a] at v
  apply Matrix.mulVec_injective_of_isUnit ((slope F x x).isUnit_iff_isUnit_det.mpr d)
  rw [e]
  exact funext fun i => scalar_eps.mp (congrFun v i)

end
end EPI.Incidence
