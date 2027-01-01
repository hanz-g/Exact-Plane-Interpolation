import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.ReesAlgebra.Grading

/-! A homogeneous numerator splitting in the literal Rees algebra of
a two-generator graph ideal. The additional degree is the actual positive
twisting weight. This is not derived cohomology or a flatness assertion. -/
namespace BiranII.SecondGraphNativeWeightedNumerator
open Polynomial
open scoped BigOperators
set_option autoImplicit false
universe u

variable {R : Type u} [CommRing R]

private theorem splitBinomialTerm
    (X Y J : Ideal R) (hX : X ≤ J) (hY : Y ≤ J)
    (N m i : ℕ) (hmi : m ≤ i) (hi : i ≤ N) :
    X ^ i * Y ^ (N - i) ≤ X ^ m * J ^ (N - m) := by
  calc
    X ^ i * Y ^ (N - i) = X ^ m * (X ^ (i - m) * Y ^ (N - i)) := by
      rw [← mul_assoc, ← pow_add, show m + (i - m) = i by omega]
    _ ≤ X ^ m * (J ^ (i - m) * J ^ (N - i)) :=
      Ideal.mul_mono_right (Ideal.mul_mono
        (Ideal.pow_right_mono hX _) (Ideal.pow_right_mono hY _))
    _ = X ^ m * J ^ (N - m) := by
      rw [← pow_add, show i - m + (N - i) = N - m by omega]

/-- Each term of total degree `m+m+n` admits an (a^m)- or (b^m)-factor,
with its residual coefficient still in the exact power (J^{m+n}). -/
theorem native_graph_weighted_ideal_numerator_split
    (J : Ideal R) (a b : R) (hJ : Ideal.span ({a, b} : Set R) = J)
    (m n : ℕ) {r : R} (hr : r ∈ J ^ (m + m + n)) :
    ∃ s ∈ J ^ (m + n), ∃ t ∈ J ^ (m + n), r = b ^ m * t - a ^ m * s := by
  let X : Ideal R := Ideal.span ({a} : Set R)
  let Y : Ideal R := Ideal.span ({b} : Set R)
  let N : ℕ := m + m + n
  have hXY : X ⊔ Y = J := by
    change Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R) = J
    rw [← Ideal.span_insert, hJ]
  have hX : X ≤ J := (show X ≤ X ⊔ Y from le_sup_left).trans hXY.le
  have hY : Y ≤ J := (show Y ≤ X ⊔ Y from le_sup_right).trans hXY.le
  have hle : J ^ N ≤ X ^ m * J ^ (m + n) ⊔ Y ^ m * J ^ (m + n) := by
    have hsum : X + Y = J := Ideal.add_eq_sup.trans hXY
    have hbin : J ^ N =
        ∑ i ∈ Finset.range (N + 1), X ^ i * Y ^ (N - i) * (N.choose i : Ideal R) :=
      (congrArg (fun K : Ideal R => K ^ N) hsum.symm).trans (add_pow X Y N)
    rw [hbin, Ideal.sum_eq_sup]
    apply Finset.sup_le
    intro i hi'
    have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
    have hN : N - m = m + n := by dsimp [N]; omega
    refine Ideal.mul_le_left.trans ?_
    by_cases ha : m ≤ i
    · have q := splitBinomialTerm X Y J hX hY N m i ha hi
      rw [hN] at q
      exact q.trans le_sup_left
    · have hb : m ≤ N - i := by
        have hNN : N = m + m + n := rfl
        omega
      have q := splitBinomialTerm Y X J hY hX N m (N - i) hb (by omega)
      rw [show N - (N - i) = i by omega, hN] at q
      rw [mul_comm (X ^ i) (Y ^ (N - i))]
      exact q.trans le_sup_right
  have hr' := hle hr
  change r ∈ Ideal.span ({a} : Set R) ^ m * J ^ (m + n) ⊔
    Ideal.span ({b} : Set R) ^ m * J ^ (m + n) at hr'
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow] at hr'
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hr'
  obtain ⟨s, hs, hsu⟩ := Ideal.mem_span_singleton_mul.mp hu
  obtain ⟨t, ht, htv⟩ := Ideal.mem_span_singleton_mul.mp hv
  refine ⟨-s, (J ^ (m + n)).neg_mem hs, t, ht, ?_⟩
  rw [← huv, ← hsu, ← htv]
  ring

/-- The corresponding literal splitting in the degree of the original
Rees algebra. A twisted overlap numerator divides by the same pivots. -/
theorem native_graph_weighted_rees_numerator_split
    (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a, b} : Set R) = J)
    (m n : ℕ) {w : reesAlgebra J}
    (hw : w ∈ reesAlgebra.grade J (m + m + n)) :
    ∃ y ∈ reesAlgebra.grade J (m + n), ∃ z ∈ reesAlgebra.grade J (m + n),
      w = y * reesAlgebra.monomialDegreeOne hb ^ m -
        z * reesAlgebra.monomialDegreeOne ha ^ m := by
  obtain ⟨r, hr, hrw⟩ := reesAlgebra.mem_grade_iff.mp hw
  obtain ⟨s, hs, t, ht, hrs⟩ := native_graph_weighted_ideal_numerator_split J a b hJ m n hr
  refine ⟨⟨monomial (m + n) t, reesAlgebra.monomial_mem.mpr ht⟩,
    reesAlgebra.monomial_mem_grade ht,
    ⟨monomial (m + n) s, reesAlgebra.monomial_mem.mpr hs⟩,
    reesAlgebra.monomial_mem_grade hs, Subtype.ext ?_⟩
  rw [← hrw, hrs, show m + m + n = m + n + m by omega]
  simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow,
    reesAlgebra.coe_monomialDegreeOne, monomial_pow, one_mul, monomial_mul_monomial, ← map_sub]
  exact congrArg (monomial (m + n + m)) (by ac_rfl)

end BiranII.SecondGraphNativeWeightedNumerator
