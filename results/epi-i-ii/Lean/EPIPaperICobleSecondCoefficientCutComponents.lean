import EPIPaperICobleSecondNativeExceptionalPolynomialActualRatio

/-! On the actual degree-one chart at the second generator g, the
coefficient-zero cut has the schematic component ideals (g) and (τ/g).
Unlike an equality of zero sets, this identifies their intersection as
ideals in the genuine native ring for the same Rees construction. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open BiranII
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

theorem nativeSecondCoefficientCut_components
    (E : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (hX : E (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X) :
    (nativeExceptionalIdeal I t) ⊓ Ideal.span (Set.singleton (reesChartRatio I t s)) =
      Ideal.span (Set.singleton (algebraMap A (actualReesChart I t) s.val)) := by
  let B := actualReesChart I t
  let K := nativeExceptionalIdeal I t
  let u : B := algebraMap A B t.val
  let y : B := reesChartRatio I t s
  let τ : B := algebraMap A B s.val
  let J : Ideal B := Ideal.span (Set.singleton y)
  let q : B →+* nativeExceptionalChartRing I t := nativeExceptionalChartQuotient I t
  let Q : B →+* (A ⧸ I)[X] := E.toRingHom.comp q
  have hτ : u * y = τ := cobleSecondNativeChart_ratio_relation I t s
  have hy : Q y = Polynomial.X := hX
  change K ⊓ J = Ideal.span (Set.singleton τ)
  apply le_antisymm
  · intro z hz
    have hz' : z ∈ K ∧ z ∈ J := hz
    have hqz : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz'.1
    have hQz : Q z = 0 := (congrArg E hqz).trans (map_zero E)
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton'.mp hz'.2
    have hQwy : Q w * (Polynomial.X : (A ⧸ I)[X]) = 0 := by
      calc
        _ = Q w * Q y := congrArg (fun a : (A ⧸ I)[X] => Q w * a) hy.symm
        _ = Q (w * y) := (map_mul Q w y).symm
        _ = Q z := congrArg Q hw
        _ = 0 := hQz
    have hQw : Q w = 0 := (mem_nonZeroDivisors_iff_right.mp
      (Polynomial.X_mem_nonZeroDivisors (R := A ⧸ I))) (Q w) hQwy
    have hqw : q w = 0 := E.injective (hQw.trans (map_zero E).symm)
    have hwK : w ∈ Ideal.span (Set.singleton u) := Ideal.Quotient.eq_zero_iff_mem.mp hqw
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hwK
    refine Ideal.mem_span_singleton'.mpr ⟨c,?_⟩
    calc
      c * τ = c * (u * y) := congrArg (fun x : B => c * x) hτ.symm
      _ = (c * u) * y := (mul_assoc _ _ _).symm
      _ = w * y := congrArg (fun x : B => x * y) hc
      _ = z := hw
  · intro z hz
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton'.mp hz
    change z ∈ K ∧ z ∈ J
    constructor
    · change z ∈ Ideal.span (Set.singleton u)
      refine Ideal.mem_span_singleton'.mpr ⟨w * y,?_⟩
      calc
        (w * y) * u = w * (u * y) := by rw [mul_assoc, mul_comm y u]
        _ = w * τ := congrArg (fun x : B => w * x) hτ
        _ = z := hw
    · refine Ideal.mem_span_singleton'.mpr ⟨w * u,?_⟩
      calc
        (w * u) * y = w * (u * y) := mul_assoc _ _ _
        _ = w * τ := congrArg (fun x : B => w * x) hτ
        _ = z := hw

end EPIPaperI.CobleSecondBlowupChart
