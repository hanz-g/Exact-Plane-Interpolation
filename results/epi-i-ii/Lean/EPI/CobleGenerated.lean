import EPI.CobleSpots

/-! Global generation expressed on affine points, the line at infinity and every exceptional direction. It is preserved by products of bounded systems. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open EPI.Leading

structure Generated (v : Ten → K × K) (a : Div) : Prop where
  bounds : Nonnegative a
  away : ∀ P : Spot v, ∃ f ∈ sections v a, value P a f ≠ 0

theorem Generated.add (h : Generated v a) (k : Generated v b) : Generated v (a+b) := by
  refine ⟨h.bounds.add k.bounds,fun P => ?_⟩
  obtain ⟨r,l,e⟩ := h.away P
  obtain ⟨s,m,n⟩ := k.away P
  exact ⟨_,sections_mul h.bounds.1 k.bounds.1 l m,
    by rw [value_mul P h.bounds k.bounds l m];exact mul_ne_zero e n⟩

theorem Generated.zero (v : Ten → K × K) : Generated v 0 := by
  have h := actual_unit v (f:=(1:R K)) isUnit_one
  refine ⟨h.nonnegative,fun P => ⟨1,h.mem,?_⟩⟩
  cases P <;> simp [value,ordersOf,top,homogeneousComponent_zero]

theorem Generated.multiple (h : Generated v a) (n : ℕ) : Generated v (n • a) := by
  induction n with
  | zero => rw [zero_smul];exact Generated.zero _
  | succ n ih => rw [succ_nsmul];exact ih.add h

theorem Generated.sum {ι : Type*} (s : Finset ι) {A : ι → Div}
    (h : ∀ i ∈ s, Generated v (A i)) : Generated v (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact Generated.zero _
  | @insert x s m ih =>
    rw [sum_insert m]
    exact (h x (mem_insert_self ..)).add (ih fun i l => h i (mem_insert_of_mem l))

theorem Generated.plane (v : Ten → K × K) : Generated v plane := by
  have o : (1:R K) ∈ sections v Coble.plane :=
    mem_sections.mpr ⟨by simp,fun i => by simp [ordersOf,Coble.plane]⟩
  refine ⟨⟨by decide,fun _ => le_rfl⟩,fun P => ?_⟩
  cases P with
  | ordinary => exact ⟨1,o,by simp [value]⟩
  | above => exact ⟨1,o,by simp [value,ordersOf,Coble.plane,top,homogeneousComponent_zero]⟩
  | infinity x h =>
    obtain ⟨i,e⟩ := h
    refine ⟨X i,by simpa using (linear_mem (v:=v) i 0),?_⟩
    change eval x (top 1 (X i)) ≠ 0
    rwa [show top 1 (X i : R K) = X i from homogeneousComponent_eq_self (isHomogeneous_X ..),eval_X]

end
end EPI.Incidence.Coble
