import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Tactic.Ring

/-! Native two-generator graph ideal powers, with the regular pair on
the coefficient ring. Cancelling one pivot in a weighted overlap must
leave the original smaller ideal power; no reduced or field model. -/
namespace BiranII.SecondGraphNativeWeightedPivotColon
open scoped nonZeroDivisors
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

private theorem two_ideal_power_split_left (X Y : Ideal R) (n : ℕ) :
    (X ⊔ Y) ^ (n + 1) = X * (X ⊔ Y) ^ n ⊔ Y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply le_antisymm
    · rw [pow_succ' (X ⊔ Y) (n + 1), Ideal.sup_mul]
      refine sup_le le_sup_left ?_
      calc
        Y * (X ⊔ Y) ^ (n + 1) = Y * (X * (X ⊔ Y) ^ n ⊔ Y ^ (n + 1)) :=
          congrArg (Y * ·) ih
        _ = X * (Y * (X ⊔ Y) ^ n) ⊔ Y ^ (n + 1 + 1) := by
          rw [Ideal.mul_sup, mul_left_comm Y X, pow_succ' Y (n + 1)]
        _ ≤ X * (X ⊔ Y) ^ (n + 1) ⊔ Y ^ (n + 1 + 1) := by
          refine sup_le_sup (Ideal.mul_mono_right ?_) le_rfl
          rw [pow_succ' (X ⊔ Y) n]
          exact Ideal.mul_mono_left le_sup_right
    · calc
        _ ≤ (X ⊔ Y) * (X ⊔ Y) ^ (n + 1) := by
          refine sup_le (Ideal.mul_mono_left le_sup_left) ?_
          rw [← pow_succ' (X ⊔ Y) (n + 1)]
          exact Ideal.pow_right_mono le_sup_right (n + 1 + 1)
        _ = _ := (pow_succ' (X ⊔ Y) (n + 1)).symm

theorem native_graph_pivot_cancel_one_ideal_power
    (J : Ideal R) (a b : R) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (ha0 : a ∈ R⁰)
    (hb0 : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰)
    (n : ℕ) {r : R} (hr : a * r ∈ J ^ (n + 1)) :
    r ∈ J ^ n := by
  let X : Ideal R := Ideal.span ({a} : Set R)
  let Y : Ideal R := Ideal.span ({b} : Set R)
  let q : R →+* R ⧸ X := Ideal.Quotient.mk X
  have hXY : X ⊔ Y = J := by
    change Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R) = J
    rw [← Ideal.span_insert, hJ]
  have hsplit : J ^ (n + 1) = X * J ^ n ⊔ Ideal.span ({b ^ (n + 1)} : Set R) := by
    have h := two_ideal_power_split_left X Y n
    rw [hXY] at h
    change J ^ (n + 1) = X * J ^ n ⊔ Ideal.span ({b} : Set R) ^ (n + 1) at h
    rwa [Ideal.span_singleton_pow] at h
  rw [hsplit] at hr
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hr
  obtain ⟨s, hs, hsu⟩ := Ideal.mem_span_singleton_mul.mp hu
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hv
  have hsum : a * s + b ^ (n + 1) * t = a * r :=
    (congrArg₂ (· + ·) hsu ht.symm).trans huv
  have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  have hqb : q (b ^ (n + 1)) ∈ (R ⧸ X)⁰ := by
    rw [map_pow]
    exact pow_mem hb0 (n + 1)
  have hqt0 : q (b ^ (n + 1)) * q t = 0 := by
    have h := congrArg q hsum
    simpa only [map_add, map_mul, hqa, zero_mul, zero_add] using h
  have hqt : q t = 0 := mem_nonZeroDivisors_iff_left.mp hqb _ hqt0
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqt)
  have he : a * (s + b ^ (n + 1) * d) = a * r := by
    calc
      _ = a * s + b ^ (n + 1) * t := by rw [hd]; ring
      _ = _ := hsum
  have hdiff : a * ((s + b ^ (n + 1) * d) - r) = 0 := by
    rw [mul_sub, he, sub_self]
  have hr' : s + b ^ (n + 1) * d = r :=
    sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp ha0 _ hdiff)
  have hbp : b ^ (n + 1) ∈ J ^ n :=
    Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow hb (n + 1))
  rw [← hr']
  exact (J ^ n).add_mem hs ((J ^ n).mul_mem_right d hbp)

theorem native_graph_pivot_cancel_ideal_powers
    (J : Ideal R) (a b : R) (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (ha0 : a ∈ R⁰)
    (hb0 : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰)
    (m n : ℕ) (r : R) :
    a ^ m * r ∈ J ^ (m + n) ↔ r ∈ J ^ n := by
  constructor
  · induction m generalizing r with
    | zero =>
      intro hr
      simpa only [pow_zero, one_mul, Nat.zero_add] using hr
    | succ m ih =>
      intro hr
      have hm : a * (a ^ m * r) ∈ J ^ (m + n + 1) := by
        simpa only [pow_succ', mul_assoc, Nat.succ_add] using hr
      exact ih r (native_graph_pivot_cancel_one_ideal_power J a b hb hJ ha0 hb0 (m + n) hm)
  · intro hr
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha m) hr

end BiranII.SecondGraphNativeWeightedPivotColon
