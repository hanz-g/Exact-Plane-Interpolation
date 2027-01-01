import EPI.SeamNode

/-! Elimination of a single homogeneous part of a prescribed jet using the sextic. Each correction is either zero or of the precise allowed degree. -/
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

theorem homogeneous_at_zero (l : f.IsHomogeneous n) : f ∈ markedIdeal (0,0) ^ n := by
  rw [marked_iff,unshift]
  intro a b t
  exact l.coeff_eq_zero (by rw [index_degree];omega)

theorem raise (t : f ∈ markedIdeal (0,0) ^ m) (h : top m f = 0) :
    f ∈ markedIdeal (0,0) ^ (m+1) := by
  by_contra b
  exact (show ExactOrder (0,0) f m from ⟨t,b⟩).initial (by rw [unshift];exact h)

theorem Nodal.raise (h : Nodal x j) (t : f ∈ markedIdeal (0,0) ^ (m+2))
    (l : Along (m+2+1) (atNode x f)) :
    ∃ g : R K, g.totalDegree ≤ m ∧ f - j*g ∈ markedIdeal (0,0) ^ (m+2+1) := by
  obtain ⟨g,a,r⟩ := h.divide t l
  have u := homogeneous_at_zero a
  refine ⟨g,a.totalDegree_le,Seam.raise (Ideal.sub_mem _ t ?_) ?_⟩
  · rw [add_comm,pow_add]
    exact Ideal.mul_mem_mul h.order.1 u
  have z := initial_mul h.order.1 u
  rw [unshift,unshift,unshift,add_comm 2,show top m g = g from homogeneousComponent_eq_self a] at z
  rw [map_sub,sub_eq_zero,r,z]

theorem Nodal.step (h : Nodal x j) (t : f ∈ markedIdeal (0,0) ^ m)
    (l : Along (m+1) (atNode x f)) : ∃ g : R K,
    (g = 0 ∨ g.totalDegree + 2 ≤ m) ∧ f - j*g ∈ markedIdeal (0,0) ^ (m+1) := by
  rcases m with _|_|m
  · have v := endpoints_zero h.chart t l
    exact ⟨0,.inl rfl,by rw [mul_zero,sub_zero];exact Seam.raise t (constant_zero (homogeneousComponent_isHomogeneous _ _) v.1)⟩
  · have v := endpoints_zero h.chart t l
    have z := start_zero (homogeneousComponent_isHomogeneous _ _) v.1 v.2 h.chart
    exact ⟨0,.inl rfl,by rw [mul_zero,sub_zero];exact Seam.raise t z⟩
  obtain ⟨g,a,r⟩ := h.raise t l
  exact ⟨g,.inr (by omega),r⟩

end
end EPI.Incidence.Coble.Seam
