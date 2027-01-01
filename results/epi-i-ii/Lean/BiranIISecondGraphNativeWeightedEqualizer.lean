import BiranIISecondGraphNativeWeightedPivotColon

/-! Compatible native two-chart weighted numerators descend to one
literal element of the original graph ideal power after clearing the
same two pivots. The hypotheses are exactly regularity on the original
coefficient ring and on its one-pivot quotient. -/
namespace BiranII.SecondGraphNativeWeightedEqualizer
open BiranII.SecondGraphNativeWeightedPivotColon
open scoped nonZeroDivisors
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

private theorem pivot_cancel (a : R) (ha : a ∈ R⁰) {x y : R}
    (h : a * x = a * y) : x = y := by
  apply sub_eq_zero.mp
  apply mem_nonZeroDivisors_iff_left.mp ha
  exact (mul_sub a x y).trans (sub_eq_zero.mpr h)

theorem native_cross_pivot_numerators_share_coefficient
    (a b : R) (ha0 : a ∈ R⁰)
    (hb0 : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰)
    (m l : ℕ) (y z : R) (hyz : b ^ l * y = a ^ m * z) :
    ∃ s : R, y = a ^ m * s ∧ z = b ^ l * s := by
  induction m generalizing y with
  | zero =>
    refine ⟨y, by simp only [pow_zero, one_mul], ?_⟩
    simpa only [pow_zero, one_mul] using hyz.symm
  | succ m ih =>
    let X : Ideal R := Ideal.span ({a} : Set R)
    let q : R →+* R ⧸ X := Ideal.Quotient.mk X
    have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
    have hqb : q b ^ l ∈ (R ⧸ X)⁰ := pow_mem hb0 l
    have hq : q b ^ l * q y = 0 := by
      have h := congrArg q hyz
      simpa only [pow_succ' a m, map_mul, map_pow, hqa, zero_mul] using h
    have hy : q y = 0 := mem_nonZeroDivisors_iff_left.mp hqb _ hq
    have hyX : y ∈ X := Ideal.Quotient.eq_zero_iff_mem.mp hy
    obtain ⟨y0, hy0⟩ := Ideal.mem_span_singleton.mp hyX
    have h' : b ^ l * y0 = a ^ m * z := by
      apply pivot_cancel a ha0
      calc
        a * (b ^ l * y0) = b ^ l * y := by rw [hy0]; ring
        _ = a ^ (m + 1) * z := hyz
        _ = a * (a ^ m * z) := by rw [pow_succ', mul_assoc]
    obtain ⟨s, hs, hz⟩ := ih y0 h'
    exact ⟨s, by rw [hy0, hs, pow_succ', mul_assoc], hz⟩

/-- The recovered same base coefficient is in the actual power; its
multiples recover both chart numerators without changing the pivots. -/
theorem native_compatible_weighted_numerators_descend_to_original_power
    (J : Ideal R) (a b : R) (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (ha0 : a ∈ R⁰)
    (hb0 : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰)
    (m l n : ℕ) (y z : R) (hy : y ∈ J ^ (m + n))
    (hyz : b ^ l * y = a ^ m * z) :
    ∃! s : R, s ∈ J ^ n ∧ y = a ^ m * s ∧ z = b ^ l * s := by
  obtain ⟨s, hs, hz⟩ := native_cross_pivot_numerators_share_coefficient a b ha0 hb0 m l y z hyz
  have hpm : a ^ m * s ∈ J ^ (m + n) := by rw [← hs]; exact hy
  have hsm : s ∈ J ^ n := (native_graph_pivot_cancel_ideal_powers J a b ha hb hJ ha0 hb0 m n s).mp hpm
  refine ⟨s, ⟨hsm, hs, hz⟩, ?_⟩
  intro t ht
  exact pivot_cancel (a ^ m) (pow_mem ha0 m) (ht.2.1.symm.trans hs)

end BiranII.SecondGraphNativeWeightedEqualizer
