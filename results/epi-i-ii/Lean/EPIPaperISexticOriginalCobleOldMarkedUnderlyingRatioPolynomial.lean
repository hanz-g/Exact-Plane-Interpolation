import EPIPaperISexticOriginalCobleAffineCenterMarkedCut
import EPIPaperICobleSecondNativeExceptionalPolynomialActualRatio
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Polynomial directions on the genuine one-mark native charts of the original old labels.
These are the actual one-mark charts on the target of the verified separator equivalence, not
the whole old fibre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open EPIOneMarkedRees EPIOneMarkedRees.Overlap.Fractions BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.ActualPlaneChartZero (Poly₂)
open scoped Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalOldMarkedNativeIndex (i : Fin 10) (j : Fin 2) :
    actualReesIndex (markedIdeal (originalCobleAffineOrderedMark K i)) :=
  ⟨markedGenerator (originalCobleAffineOrderedMark K i) j,
    markedGenerator_mem (originalCobleAffineOrderedMark K i) j,
    (markedGenerator_prime (originalCobleAffineOrderedMark K i) j).ne_zero⟩

def originalOldOtherNativeIndex (j : Fin 2) : Fin 2 :=
  if j = 0 then 1 else 0

omit [CharZero K] [IsAlgClosed K] in
private theorem marked_generator_opposite_not_dvd (p : K × K) (j : Fin 2) :
    ¬ markedGenerator p j ∣ markedGenerator p (originalOldOtherNativeIndex j) := by
  have h₀ := first_markedGenerator_not_dvd_second p
  have h₁ : ¬ markedGenerator p 1 ∣ markedGenerator p 0 := fun h =>
    h₀ ((markedGenerator_prime p 1).irreducible.associated_of_dvd
      (markedGenerator_prime p 0).irreducible h).symm.dvd
  fin_cases j
  · exact h₀
  · exact h₁

omit [CharZero K] [IsAlgClosed K] in
private theorem old_marked_pair_span (p : K × K) (j : Fin 2) :
    markedIdeal p =
      Ideal.span ({markedGenerator p j,markedGenerator p (originalOldOtherNativeIndex j)} : Set (Poly₂ K)) := by
  unfold markedIdeal
  congr 1
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    fin_cases a <;> fin_cases j <;> simp [originalOldOtherNativeIndex]
  · intro h
    rcases (show q = markedGenerator p j ∨ q = markedGenerator p (originalOldOtherNativeIndex j) from h) with h | h
    · exact ⟨j,h.symm⟩
    · exact ⟨originalOldOtherNativeIndex j,h.symm⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem old_marked_opposite_regular (p : K × K) (j : Fin 2) :
    ∀ x : Poly₂ K, markedGenerator p (originalOldOtherNativeIndex j)*x ∈
      Ideal.span (Set.singleton (markedGenerator p j)) →
      x ∈ Ideal.span (Set.singleton (markedGenerator p j)) := by
  let a := markedGenerator p j
  let b := markedGenerator p (originalOldOtherNativeIndex j)
  have ha : Prime a := markedGenerator_prime p j
  have hp : (Ideal.span (Set.singleton a)).IsPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  have hb : b ∉ Ideal.span (Set.singleton a) := fun h =>
    marked_generator_opposite_not_dvd K p j (Ideal.mem_span_singleton.mp h)
  exact fun x hx => (hp.mem_or_mem hx).resolve_left hb

theorem original_old_marked_residue_point_eval (i : Fin 10) :
    let p := originalCobleAffineOrderedMark K i
    ∃ e : (Poly₂ K ⧸ markedIdeal p) ≃+* K, ∀ f : Poly₂ K,
      e (Ideal.Quotient.mk (markedIdeal p) f) = MvPolynomial.eval (markCoordinate p) f := by
  let p := originalCobleAffineOrderedMark K i
  let eval : Poly₂ K →+* K := MvPolynomial.eval (markCoordinate p)
  have hk : eval.ker = markedIdeal p := by
    ext f
    exact (RingHom.mem_ker (f := eval)).trans (EPI.MarkedCenter.vanishes p f).symm
  have hs : Function.Surjective eval := fun c => ⟨MvPolynomial.C c,MvPolynomial.eval_C c⟩
  let a := Ideal.quotEquivOfEq hk.symm
  let b := eval.quotientKerEquivOfSurjective hs
  refine ⟨a.trans b,fun f => ?_⟩
  exact (congrArg b (Ideal.quotEquivOfEq_mk hk.symm f)).trans
    (RingHom.quotientKerEquivOfSurjective_apply_mk hs f)

theorem original_old_marked_native_chart_polynomial_reads_same_ratio (i : Fin 10) (j : Fin 2) :
    let p := originalCobleAffineOrderedMark K i
    let I := markedIdeal p
    let t := originalOldMarkedNativeIndex K i j
    let s := originalOldMarkedNativeIndex K i (originalOldOtherNativeIndex j)
    ∃ E : nativeExceptionalChartRing I t ≃+* Polynomial K,
      (∀ r : Poly₂ K, E (nativeExceptionalChartBase I t (Ideal.Quotient.mk I r)) =
        Polynomial.C (MvPolynomial.eval (markCoordinate p) r)) ∧
      E (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X := by
  let p := originalCobleAffineOrderedMark K i
  let I := markedIdeal p
  let t := originalOldMarkedNativeIndex K i j
  let s := originalOldMarkedNativeIndex K i (originalOldOtherNativeIndex j)
  obtain ⟨e,he⟩ := original_old_marked_residue_point_eval K i
  obtain ⟨E,hC,hX⟩ := nativeExceptionalChart_polynomial_of_actualPair I t.val s.val
    (old_marked_pair_span K p j) t s rfl rfl (old_marked_opposite_regular K p j)
  refine ⟨E.trans (Polynomial.mapEquiv e),fun r => ?_,?_⟩
  · change (Polynomial.mapEquiv e) (E (nativeExceptionalChartBase I t (Ideal.Quotient.mk I r))) = _
    rw [hC]
    exact (Polynomial.map_C e.toRingHom).trans (congrArg Polynomial.C (he r))
  · change (Polynomial.mapEquiv e) (E (nativeExceptionalChartQuotient I t (reesChartRatio I t s))) = _
    exact (congrArg (Polynomial.mapEquiv e) hX).trans (Polynomial.map_X e.toRingHom)

end EPIPaperISexticProj.E0AlgebraicSpecialization
