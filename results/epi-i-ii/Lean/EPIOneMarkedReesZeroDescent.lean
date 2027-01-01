import EPIOneMarkedReesFractionReadback
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Prime.Lemmas

/-! Descent for arbitrary compatible sections on the two actual affine Rees charts
of the one fixed ordered affine mark. This is the ambient (exponent zero) equalizer
for the two named native coefficient arrows, not a global sheaf or rank statement. -/

open MvPolynomial

namespace EPIOneMarkedRees.Overlap.Fractions
noncomputable section

variable {K : Type*} [Field K]

/-- Same explicit coordinate shift as the contraction proof, whose shift is private. -/
private def orderedShift (p : K × K) : R K ≃ₐ[K] R K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (markedGenerator p))
    (MvPolynomial.aeval (fun i : Fin 2 => (X i : R K) + C (markCoordinate p i)))
    (MvPolynomial.algHom_ext fun i => by
      simp [markedGenerator, AlgHom.comp_apply, MvPolynomial.algebraMap_eq])
    (MvPolynomial.algHom_ext fun i => by
      simp [markedGenerator, AlgHom.comp_apply])

private theorem orderedShift_X (p : K × K) (i : Fin 2) :
    orderedShift p (X i) = markedGenerator p i :=
  MvPolynomial.aeval_X _ _

theorem markedGenerator_prime (p : K × K) (i : Fin 2) : Prime (markedGenerator p i) := by
  rw [← orderedShift_X p i]
  exact (MulEquiv.prime_iff (p := (X i : R K)) (orderedShift p).toRingEquiv.toMulEquiv).mpr
    (MvPolynomial.prime_X (R := K) (i := i))

theorem first_markedGenerator_not_dvd_second (p : K × K) :
    ¬ markedGenerator p 0 ∣ markedGenerator p 1 := by
  rw [← orderedShift_X p 0, ← orderedShift_X p 1]
  intro h
  have hd : (X 0 : R K) ∣ X 1 := by
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd (orderedShift p).symm h
  exact (by decide : (0 : Fin 2) ≠ 1) (MvPolynomial.X_dvd_X.mp hd)

theorem original_cross_numerators_descend (p : K × K) (r s : ℕ) (f g : R K)
    (h : markedGenerator p 1 ^ s * f = markedGenerator p 0 ^ r * g) :
    ∃ t : R K, f = markedGenerator p 0 ^ r * t ∧ g = markedGenerator p 1 ^ s * t := by
  let u := markedGenerator p 0
  let v := markedGenerator p 1
  have hprime : Prime u := markedGenerator_prime p 0
  have hnv : ¬u ∣ v ^ s :=
    fun e => first_markedGenerator_not_dvd_second p (hprime.dvd_of_dvd_pow e)
  have hDvd : u ^ r ∣ v ^ s * f := ⟨g, h⟩
  obtain ⟨t, ht⟩ := hprime.pow_dvd_of_dvd_mul_left r hnv hDvd
  refine ⟨t, ht, mul_left_cancel₀ (pow_ne_zero r hprime.ne_zero) ?_⟩
  calc
    u ^ r * g = v ^ s * f := h.symm
    _ = u ^ r * (v ^ s * t) := by rw [ht]; ac_rfl

/-- Arbitrary compatible sections on the two fixed charts come from one original polynomial. -/
theorem actual_twoChart_zero_descent (p : K × K)
    (x : NativeChart p 0) (y : NativeChart p 1) (h : restrictLeft p x = restrictRight p y) :
    ∃! t : R K, nativeCoeff p 0 t = x ∧ nativeCoeff p 1 t = y := by
  obtain ⟨r, s, f, g, hf, hg, hcross⟩ := compatible_numerators p x y h
  obtain ⟨t, htF, htG⟩ := original_cross_numerators_descend p r s f g hcross
  have hbase (i : Fin 2) : baseCoeff K (markedGenerator p i) ≠ 0 :=
    fun e => (markedGenerator_prime p i).ne_zero (IsFractionRing.to_map_eq_zero_iff.mp e)
  have hx : nativeCoeff p 0 t = x := by
    apply chartFrac_injective p 0
    apply mul_right_cancel₀ (pow_ne_zero r (hbase 0))
    calc
      chartFrac p 0 (nativeCoeff p 0 t) * baseCoeff K (markedGenerator p 0) ^ r =
          baseCoeff K t * baseCoeff K (markedGenerator p 0) ^ r := by rw [chartFrac_nativeCoeff]
      _ = baseCoeff K (markedGenerator p 0 ^ r * t) := by rw [map_mul, map_pow, mul_comm]
      _ = baseCoeff K f := congrArg (baseCoeff K) htF.symm
      _ = chartFrac p 0 x * baseCoeff K (markedGenerator p 0) ^ r := hf.symm
  have hy : nativeCoeff p 1 t = y := by
    apply chartFrac_injective p 1
    apply mul_right_cancel₀ (pow_ne_zero s (hbase 1))
    calc
      chartFrac p 1 (nativeCoeff p 1 t) * baseCoeff K (markedGenerator p 1) ^ s =
          baseCoeff K t * baseCoeff K (markedGenerator p 1) ^ s := by rw [chartFrac_nativeCoeff]
      _ = baseCoeff K (markedGenerator p 1 ^ s * t) := by rw [map_mul, map_pow, mul_comm]
      _ = baseCoeff K g := congrArg (baseCoeff K) htG.symm
      _ = chartFrac p 1 y * baseCoeff K (markedGenerator p 1) ^ s := hg.symm
  refine ⟨t, ⟨hx, hy⟩, fun z hz => IsFractionRing.injective (R K) (BaseFrac K) ?_⟩
  simpa only [chartFrac_nativeCoeff] using congrArg (chartFrac p 0) (hz.1.trans hx.symm)

end
end EPIOneMarkedRees.Overlap.Fractions
