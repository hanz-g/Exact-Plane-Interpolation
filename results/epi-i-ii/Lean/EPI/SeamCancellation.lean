import EPI.SeamScale
import EPI.SeamAlignTrace

/-! Both constant coefficients of the translated normal frame have order at least two. The normalization unit in the second column is essential here. -/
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

theorem Aligned.first (o : Marked.Open x) (t : Aligned x f) :
    Along 2 (inc (axis K) * atNode x f) := by
  have a := Along.axis (K:=K) 1
  rw [pow_one] at a
  have h := a.mul (along_of_mem o t.order)
  norm_num at h
  exact h

theorem Aligned.second [CharZero K] (o : Marked.Open x) (t : Aligned x f) :
    Along 2 (inc (axis K) * ratio x + inc (conic K) * atNode x f) := by
  obtain ⟨F,l,rfl⟩ := lift_form t.degree
  apply Along.cancel (rel_chart o).pow_right (p:=(V x 0)^6)
  have y := pow_ne_zero 6 (inc_ne (chart_ne x))
  rw [ratio,map_pow,mul_add,mul_left_comm (_^6) (inc (axis K)),mul_div_cancel₀ _ y,
    mul_left_comm (_^6) (inc (conic K)),affine_formula _ l,Cusp.trace_formula l t.order x,
    pow_one,← map_pow,← map_mul,← map_mul,← map_add,along_inc]
  rw [show axis K * finite x ^ 2 + conic K * (axis K * jetTrace x 6 1 (affine F)) =
      axis K * discrepancy x (affine F) by unfold discrepancy;ring,sq]
  exact mul_dvd_mul_left _ t.divisible

theorem Along.times (h : Along m a) (l : Along 0 b) : Along m (a*b) := by
  have t := h.mul l
  rw [add_zero] at t
  exact t

theorem Along.scale (l : Along 0 a) (h : Along m b) : Along m (a*b) := by
  rw [mul_comm];exact h.times l

theorem Along.sum {ι : Type*} (s : Finset ι) (T : ι → Rat K) (h : ∀ i ∈ s, Along m (T i)) :
    Along m (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact Along.zero _
  | insert i s t ih =>
    rw [sum_insert t]
    exact (h i (mem_insert_self _ _)).add (ih (fun j v => h j (mem_insert_of_mem v)))

end
end EPI.Incidence.Coble.Seam
