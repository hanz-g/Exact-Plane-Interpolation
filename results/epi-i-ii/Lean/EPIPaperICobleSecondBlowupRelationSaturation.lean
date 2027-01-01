import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Span

/-! Reconstructed coefficientwise saturation for the actual local second
blow-up chart relation. Only the regular-pair hypotheses are used. -/
namespace EPIPaperI.CobleSecondBlowupChart

open Polynomial
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] [IsDomain A]

/-- The same pair is regular in the opposite order at these chart rings. -/
theorem tau_regular_mod_seam (a b : A) (ha : a ≠ 0)
    (hreg : ∀ x : A, b*x ∈ Ideal.span (Set.singleton a) → x ∈ Ideal.span (Set.singleton a)) :
    ∀ x : A, a*x ∈ Ideal.span (Set.singleton b) → x ∈ Ideal.span (Set.singleton b) := by
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
  have hy' : b*y ∈ Ideal.span (Set.singleton a) :=
    Ideal.mem_span_singleton.mpr ⟨x,hy.symm⟩
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (hreg y hy')
  apply Ideal.mem_span_singleton.mpr
  refine ⟨z,mul_left_cancel₀ ha ?_⟩
  calc a*x = b*y := hy
    _ = a*(b*z) := by rw [hz, mul_left_comm b a z]

theorem cobleSecondRelation_cancel (a b : A) (ha : a ≠ 0)
    (hreg : ∀ x : A, b*x ∈ Ideal.span (Set.singleton a) → x ∈ Ideal.span (Set.singleton a))
    (P : A[X])
    (hP : C a * P ∈ Ideal.span (Set.singleton (C a*X-C b))) :
    P ∈ Ideal.span (Set.singleton (C a*X-C b)) := by
  obtain ⟨Q,hQ⟩ := Ideal.mem_span_singleton.mp hP
  have hDiv : C a ∣ Q := (C_dvd_iff_dvd_coeff a Q).mpr (by
    intro n
    have he : a*P.coeff n = a*(X*Q).coeff n-b*Q.coeff n := by
      simpa only [sub_mul, mul_assoc, coeff_sub, coeff_C_mul] using
        congrArg (fun p : A[X] => p.coeff n) hQ
    have hb : b*Q.coeff n = a*((X*Q).coeff n-P.coeff n) := by
      calc
        _ = a*(X*Q).coeff n-(a*(X*Q).coeff n-b*Q.coeff n) := by ring
        _ = _ := by rw [← he, mul_sub]
    exact Ideal.mem_span_singleton.mp (hreg (Q.coeff n)
      (Ideal.mem_span_singleton.mpr ⟨_,hb⟩)))
  obtain ⟨R,hR⟩ := hDiv
  apply Ideal.mem_span_singleton.mpr
  refine ⟨R,mul_left_cancel₀ (C_ne_zero.mpr ha) ?_⟩
  calc
    C a * P = (C a * X - C b) * Q := hQ
    _ = C a * ((C a * X - C b) * R) := by rw [hR, mul_left_comm (C a * X - C b) (C a) R]

/-- Saturation by every power of the actual first generator. -/
theorem cobleSecondRelation_cancel_pow (a b : A) (ha : a ≠ 0)
    (hreg : ∀ x : A, b*x ∈ Ideal.span (Set.singleton a) → x ∈ Ideal.span (Set.singleton a))
    (P : A[X]) (n : ℕ)
    (hP : (C a)^n * P ∈ Ideal.span (Set.singleton (C a*X-C b))) :
    P ∈ Ideal.span (Set.singleton (C a*X-C b)) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hP
  | succ n ih =>
      apply ih
      apply cobleSecondRelation_cancel a b ha hreg
      simpa only [pow_succ', mul_assoc] using hP

end EPIPaperI.CobleSecondBlowupChart
