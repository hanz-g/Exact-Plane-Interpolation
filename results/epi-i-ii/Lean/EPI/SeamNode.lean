import EPI.SeamAffine

/-! Restriction at the two preimages of an ordinary node. The first possible nonzero homogeneous part controls the next unit of vanishing. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

variable {x : Point K} {p q : Bin K} {F : H 3 K}

open EPI.Leading

variable {a b : Rat K}

structure Nodal (x : Point K) (j : R K) : Prop where
  chart : Marked.Open x
  order : ExactOrder (0,0) j 2
  vanishes : atNode x j = 0

theorem node [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (z : Equation (point e) F) : Nodal (point e) (affine F) := by
  refine ⟨opens e,?_,?_⟩
  · have t := (affine_sextic e z).1.order 0
    rw [first_site] at t
    exact t
  have r := affine_formula (point e) z.degree
  rw [z.vanishes,map_zero] at r
  exact (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ (inc_ne (chart_ne _)))

theorem along_of_mem (o : Marked.Open x) (t : f ∈ markedIdeal (0,0) ^ m) :
    Along m (atNode x f) := by
  obtain ⟨F,l,rfl⟩ := lift_form (le_refl f.totalDegree)
  rw [along_pull o l, Cusp.trace_formula l t x]
  exact dvd_mul_right _ _

theorem endpoints_zero (o : Marked.Open x) (t : f ∈ markedIdeal (0,0) ^ m)
    (l : Along (m+1) (atNode x f)) : atStart (top m f) = 0 ∧ atEnd x (top m f) = 0 := by
  let d := f.totalDegree
  obtain ⟨F,b,rfl⟩ := lift_form (f:=f) (le_refl d)
  rw [along_pull o b,Cusp.trace_formula b t x,pow_succ] at l
  obtain ⟨u,v⟩ := (mul_dvd_mul_iff_left (pow_ne_zero m (axis_nonzero K))).mp l
  constructor
  · have h := trace_start x t d
    rw [v,map_mul,show eval ![0,1] (axis K) = 0 by simp [axis],zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (show x 0 ≠ 0 from o.base))
  have h := trace_end x t d
  rw [v,map_mul,show eval ![1,0] (axis K) = 0 by simp [axis],zero_mul] at h
  exact h.symm

theorem Nodal.divide (h : Nodal x j) (t : f ∈ markedIdeal (0,0) ^ (m+2))
    (l : Along (m+2+1) (atNode x f)) :
    ∃ g : R K, g.IsHomogeneous m ∧ top (m+2) f = top 2 j * g := by
  have a := endpoints_zero h.chart t l
  have b := endpoints_zero h.chart h.order.1 (by rw [h.vanishes];exact Along.zero _)
  have c := h.order.initial
  rw [unshift] at c
  exact kernel_factor h.chart (homogeneousComponent_isHomogeneous _ _) c b.1 b.2
    (homogeneousComponent_isHomogeneous _ _) a.1 a.2

end
end EPI.Incidence.Coble.Seam
