import EPIPaperISexticOriginalBinaryProjPurePoleOnChart
import EPIPaperISexticOriginalBinaryProjSecondAxis
import EPIPaperISexticOriginalBinaryProjCommonScalar
import EPIPaperISexticOriginalBinaryProjGenericReciprocalParameters
import EPIOriginalNormalizationReciprocalPoleArithmetic

/-! Actual finite-pole terms extend across the original second axis, and an
actual pole term at that axis extends over the whole first chart. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev P := Proj (grade K)
private abbrev t := originalBinaryProjGenericParameter K
private abbrev c := originalBinaryProjCommonCoefficient K

private theorem originalBinaryProj_reciprocalParameter :
    t K 0 ≠ 0 ∧ t K 1 = (t K 0)⁻¹ := by
  have hp := originalBinaryProjGenericParameters_mul K
  have h₀ : t K 0 ≠ 0 := by
    intro h
    exact one_ne_zero (hp.symm.trans ((congrArg (fun r => r * t K 1) h).trans (zero_mul _)))
  have hr : t K 1 * t K 0 = 1 := (mul_comm _ _).trans hp
  exact ⟨h₀, ((eq_div_iff h₀).mpr hr).trans (one_div _)⟩

private theorem originalBinaryProj_fraction_evalTwo (i : Fin 2) (p q : K[X]) :
    originalBinaryProjRatFuncEquiv K i
      (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.eval₂ (c K) (t K i) / q.eval₂ (c K) (t K i) := by
  exact (map_div₀ (originalBinaryProjRatFuncEquiv K i) _ _).trans
    (congrArg₂ (fun a b : (P K).functionField => a / b)
      (originalBinaryProjRatFuncEquiv_eval₂ K i p)
      (originalBinaryProjRatFuncEquiv_eval₂ K i q))

theorem originalBinaryProj_finitePurePole_regular_outsideFirstChart
    (a : K) (n : ℕ) (h : K[X]) (hh : h = 0 ∨ h.natDegree < n)
    (y : P K) (hy : y ∉ originalBinaryProjParameterOpen K 0) :
    originalBinaryProjPurePole K 0 a n h ∈ originalBinaryProjRegularSubring K y := by
  rcases hh with hh | hh
  · subst h
    simp only [originalBinaryProjPurePole, map_zero, zero_div, Subring.zero_mem]
  let q : K[X] := (Polynomial.X - Polynomial.C a)^n
  have hq : q.Monic := (Polynomial.monic_X_sub_C a).pow n
  have hn : q.natDegree = n := by
    change ((Polynomial.X - Polynomial.C a)^n).natDegree = n
    rw [(Polynomial.monic_X_sub_C a).natDegree_pow n, Polynomial.natDegree_X_sub_C, mul_one]
  have hhd : h.natDegree < q.natDegree :=
    (congrArg (fun a : ℕ => h.natDegree < a) hn).mpr hh
  have hq1 := (EPIOriginalPrincipalParts.properFraction_reciprocal_values_at_zero h q hhd hq).2
  have hq0 : q.reverse.eval 0 ≠ 0 := fun e => one_ne_zero (hq1.symm.trans e)
  obtain ⟨z, hz, heval⟩ := originalBinaryProj_outsideFirstChart_has_zero_second_coordinate K y hy
  have hW : y ∈ originalBinaryProjPolynomialDenominatorOpen K 1 q.reverse :=
    (congrArg (fun p : P K => p ∈ originalBinaryProjPolynomialDenominatorOpen K 1 q.reverse) hz).mp
      ((originalBinaryProjPolynomialDenominator_mem_of_coordinate K 1 z 0 heval _).mpr hq0)
  have hreg := originalBinaryProjPolynomialFraction_regular K 1 (h.reflect q.natDegree)
    q.reverse y hW
  obtain ⟨ht, ht'⟩ := originalBinaryProj_reciprocalParameter K
  have e :
      originalBinaryProjPurePole K 0 a n h =
        originalBinaryProjRatFuncEquiv K 1
          (algebraMap K[X] (RatFunc K) (h.reflect q.natDegree) /
            algebraMap K[X] (RatFunc K) q.reverse) :=
    (originalBinaryProj_fraction_evalTwo K 0 h q).trans
      ((EPIOriginalPrincipalParts.properFraction_reciprocal (c K) (t K 0) ht h q
          (Nat.le_of_lt hhd)).trans
        ((congrArg (fun v : (P K).functionField =>
          (h.reflect q.natDegree).eval₂ (c K) v / q.reverse.eval₂ (c K) v) ht').symm.trans
          (originalBinaryProj_fraction_evalTwo K 1 _ _).symm))
  exact (congrArg (fun r : (P K).functionField => r ∈ originalBinaryProjRegularSubring K y) e).mpr hreg

theorem originalBinaryProj_axisPurePole_regular_onFirstChart
    (n : ℕ) (h : K[X]) (hh : h = 0 ∨ h.natDegree < n)
    (y : P K) (hy : y ∈ originalBinaryProjParameterOpen K 0) :
    originalBinaryProjPurePole K 1 0 n h ∈ originalBinaryProjRegularSubring K y := by
  rcases hh with hh | hh
  · subst h
    simp only [originalBinaryProjPurePole, map_zero, zero_div, Subring.zero_mem]
  let e := originalBinaryProjRatFuncEquiv K 0
  let j := algebraMap K[X] (RatFunc K)
  have hreg : e (j (h.reflect n)) ∈ originalBinaryProjRegularSubring K y :=
    (originalBinaryProjRegularSubring_mem_iff K y _).mpr
      ⟨originalBinaryProjParameterOpen K 0, hy, originalBinaryProjParameter_hasGeneric K 0,
        (originalBinaryProjPolynomialSectionsIso K 0).hom (h.reflect n),
        (originalBinaryProjRatFuncEquiv_polynomial K 0 (h.reflect n)).symm⟩
  obtain ⟨ht, ht'⟩ := originalBinaryProj_reciprocalParameter K
  have hd : ((Polynomial.X - Polynomial.C (0 : K))^n).eval₂ (c K) (t K 1) = (t K 1)^n := by
    simp only [map_zero, sub_zero, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hformula : originalBinaryProjPurePole K 1 0 n h = e (j (h.reflect n)) :=
    (originalBinaryProj_fraction_evalTwo K 1 h ((Polynomial.X - Polynomial.C (0 : K))^n)).trans
      ((congrArg (fun a : (P K).functionField => h.eval₂ (c K) (t K 1) / a) hd).trans
        ((congrArg (fun a : (P K).functionField => h.eval₂ (c K) a / a^n) ht').trans
          ((EPIOriginalPrincipalParts.reciprocalPole_is_polynomial (c K) (t K 0) ht h n
              (Nat.le_of_lt hh)).trans (originalBinaryProjRatFuncEquiv_eval₂ K 0 _).symm)))
  exact (congrArg (fun r : (P K).functionField => r ∈ originalBinaryProjRegularSubring K y) hformula).mpr hreg

end EPIPaperISexticProj
