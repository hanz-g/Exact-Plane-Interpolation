import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace BiranII.OriginalFirstRegularAxisIdealIntersection
set_option autoImplicit false
noncomputable section
universe u

theorem span_axes_inf_eq_mul {H : Type u} [CommRing H] {a b : H}
    (hr : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({a} : Set H)) b)) :
    Ideal.span ({a} : Set H) ⊓ Ideal.span ({b} : Set H) =
      Ideal.span ({a} : Set H) * Ideal.span ({b} : Set H) := by
  let A : Ideal H := Ideal.span ({a} : Set H)
  let B : Ideal H := Ideal.span ({b} : Set H)
  let q : H →+* H ⧸ A := Ideal.Quotient.mk A
  change A ⊓ B = A * B
  refine le_antisymm ?_ Ideal.mul_le_inf
  intro z hz
  have hz' : z ∈ A ∧ z ∈ B := hz
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hz'.2
  have hz0 : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz'.1
  have hq : q b * q y = q b * 0 := by
    rw [mul_zero, ← map_mul, mul_comm b y, hy]
    exact hz0
  have hy0 : q y = 0 := hr hq
  have hyA : y ∈ A := Ideal.Quotient.eq_zero_iff_mem.mp hy0
  rw [← hy]
  exact Ideal.mul_mem_mul hyA (Ideal.mem_span_singleton_self b)

end
end BiranII.OriginalFirstRegularAxisIdealIntersection
