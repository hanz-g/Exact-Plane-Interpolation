import EPIOneMarkedReesOverlap
import Mathlib.RingTheory.Localization.FractionRing

/-! Same original marked Rees charts and their actual restrictions, evaluated together in the
fraction field of the same base ring. This gives the numerator equation for arbitrary compatible
sections, but does not supply the ambient descended element. -/

open HomogeneousLocalization

namespace EPIOneMarkedRees.Overlap.Fractions
noncomputable section

variable {K : Type*} [Field K]

abbrev BaseFrac (K : Type*) [Field K] := FractionRing (R K)

abbrev baseCoeff (K : Type*) [Field K] : R K →+* BaseFrac K :=
  algebraMap (R K) (BaseFrac K)

/-- Evaluate the genuine Rees indeterminate at one and preserve the actual coefficients. -/
def evalAtOne (p : K × K) : reesAlgebra (markedIdeal p) →+* BaseFrac K :=
  (Polynomial.eval₂RingHom (baseCoeff K) 1).comp (reesAlgebra (markedIdeal p)).val.toRingHom

theorem evalAtOne_homogeneous (p : K × K) (n : ℕ) (a : reesAlgebra (markedIdeal p))
    (ha : a ∈ actualGrading p n) :
    evalAtOne p a = baseCoeff K ((a : Polynomial (R K)).coeff n) := by
  change Polynomial.eval₂ (baseCoeff K) 1 (a : Polynomial (R K)) = _
  conv_lhs => rw [← reesAlgebra.mem_grade_iff_monomial_coeff.mp ha]
  rw [Polynomial.eval₂_monomial, one_pow, mul_one]

theorem evalAtOne_degreeOne (p : K × K) (i : Fin 2) :
    evalAtOne p (degreeOne p i) = baseCoeff K (markedGenerator p i) := by
  change Polynomial.eval₂ (baseCoeff K) 1 ((degreeOne p i : reesAlgebra (markedIdeal p)) :
    Polynomial (R K)) = _
  rw [degreeOne, reesAlgebra.coe_monomialDegreeOne, Polynomial.eval₂_monomial, one_pow, mul_one]

private theorem markedGenerator_ne_zero (p : K × K) (i : Fin 2) : markedGenerator p i ≠ 0 := by
  intro h
  have hx : (MvPolynomial.X i : R K) = MvPolynomial.C (markCoordinate p i) := sub_eq_zero.mp h
  have hs : (Finsupp.single i 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h0
    exact Nat.one_ne_zero (by simpa using congrArg (fun d : Fin 2 →₀ ℕ => d i) h0)
  have hc := congrArg (fun f : R K => f.coeff (Finsupp.single i 1)) hx
  rw [MvPolynomial.coeff_X_same, MvPolynomial.coeff_C_of_ne_zero hs] at hc
  exact one_ne_zero hc

private theorem image_degreeOne_unit (p : K × K) (i : Fin 2) :
    IsUnit (evalAtOne p (degreeOne p i)) := by
  rw [evalAtOne_degreeOne, isUnit_iff_ne_zero]
  exact fun h => markedGenerator_ne_zero p i (IsFractionRing.to_map_eq_zero_iff.mp h)

private theorem image_product_unit (p : K × K) : IsUnit (evalAtOne p (productDegreeTwo p)) := by
  change IsUnit (evalAtOne p (degreeOne p 0 * degreeOne p 1))
  rw [map_mul]
  exact (image_degreeOne_unit p 0).mul (image_degreeOne_unit p 1)

def chartFrac (p : K × K) (i : Fin 2) : NativeChart p i →+* BaseFrac K :=
  Away.lift (actualGrading p) (evalAtOne p) (image_degreeOne_unit p i)

def overlapFrac (p : K × K) : NativeOverlap p →+* BaseFrac K :=
  Away.lift (actualGrading p) (evalAtOne p) (image_product_unit p)

theorem overlapFrac_comp_left (p : K × K) :
    (overlapFrac p).comp (restrictLeft p) = chartFrac p 0 :=
  Away.lift_comp_awayMap (evalAtOne p) (degreeOne_mem p 1)
    (rfl : productDegreeTwo p = degreeOne p 0 * degreeOne p 1)
    (image_product_unit p) (image_degreeOne_unit p 0)

theorem overlapFrac_comp_right (p : K × K) :
    (overlapFrac p).comp (restrictRight p) = chartFrac p 1 :=
  Away.lift_comp_awayMap (evalAtOne p) (degreeOne_mem p 0)
    (mul_comm (degreeOne p 0) (degreeOne p 1) :
      productDegreeTwo p = degreeOne p 1 * degreeOne p 0)
    (image_product_unit p) (image_degreeOne_unit p 1)

theorem chartFrac_mk_cleared (p : K × K) (i : Fin 2) (n : ℕ)
    (a : reesAlgebra (markedIdeal p)) (ha : a ∈ actualGrading p (n • 1)) :
    chartFrac p i (Away.mk (actualGrading p) (degreeOne_mem p i) n a ha) *
      baseCoeff K (markedGenerator p i) ^ n =
      baseCoeff K ((a : Polynomial (R K)).coeff n) := by
  have ha' : a ∈ actualGrading p n := by simpa using ha
  have hu : (↑((image_degreeOne_unit p i).unit ^ n) : BaseFrac K) =
      baseCoeff K (markedGenerator p i) ^ n := by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, evalAtOne_degreeOne]
  rw [chartFrac, Away.lift_mk, evalAtOne_homogeneous p n a ha', ← hu, mul_assoc,
    Units.inv_mul, mul_one]

theorem chartFrac_exists_cleared (p : K × K) (i : Fin 2) (z : NativeChart p i) :
    ∃ n : ℕ, ∃ f : R K, chartFrac p i z * baseCoeff K (markedGenerator p i) ^ n = baseCoeff K f := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (actualGrading p) (degreeOne_mem p i) z
  exact ⟨n, _, chartFrac_mk_cleared p i n a ha⟩

theorem chartFrac_nativeCoeff (p : K × K) (i : Fin 2) (f : R K) :
    chartFrac p i (nativeCoeff p i f) = baseCoeff K f := by
  change Away.lift (actualGrading p) (evalAtOne p) (image_degreeOne_unit p i)
    (HomogeneousLocalization.fromZeroRingHom (actualGrading p)
      (Submonoid.powers (degreeOne p i)) (algebraMap (R K) (actualGrading p 0) f)) = _
  rw [← HomogeneousLocalization.algebraMap_eq, Away.lift_algebraMap,
    ← reesAlgebra.gradeZeroEquiv_apply]
  change Polynomial.eval₂ (baseCoeff K) 1
    (((reesAlgebra.gradeZeroEquiv (markedIdeal p) f : reesAlgebra (markedIdeal p)) :
      Polynomial (R K))) = _
  rw [reesAlgebra.coe_gradeZeroEquiv, Polynomial.eval₂_C]

theorem chartFrac_injective (p : K × K) (i : Fin 2) : Function.Injective (chartFrac p i) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (actualGrading p) (degreeOne_mem p i) x
  have hc := chartFrac_mk_cleared p i n a ha
  rw [hx, zero_mul] at hc
  have hc0 : (a : Polynomial (R K)).coeff n = 0 :=
    IsFractionRing.to_map_eq_zero_iff.mp hc.symm
  have ha' : a ∈ actualGrading p n := by simpa using ha
  have hmono := reesAlgebra.mem_grade_iff_monomial_coeff.mp ha'
  rw [hc0, Polynomial.monomial_zero_right] at hmono
  have hz : a = 0 := Subtype.ext hmono.symm
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, hz, Localization.mk_zero, HomogeneousLocalization.val_zero]

theorem compatible_fraction_values (p : K × K) (x : NativeChart p 0) (y : NativeChart p 1)
    (h : restrictLeft p x = restrictRight p y) :
    chartFrac p 0 x = chartFrac p 1 y := by
  have hleft : overlapFrac p (restrictLeft p x) = chartFrac p 0 x :=
    DFunLike.congr_fun (overlapFrac_comp_left p) x
  have hright : overlapFrac p (restrictRight p y) = chartFrac p 1 y :=
    DFunLike.congr_fun (overlapFrac_comp_right p) y
  exact hleft.symm.trans ((congrArg (overlapFrac p) h).trans hright)

theorem compatible_numerators (p : K × K) (x : NativeChart p 0) (y : NativeChart p 1)
    (h : restrictLeft p x = restrictRight p y) :
    ∃ r s : ℕ, ∃ f g : R K,
      chartFrac p 0 x * baseCoeff K (markedGenerator p 0) ^ r = baseCoeff K f ∧
      chartFrac p 1 y * baseCoeff K (markedGenerator p 1) ^ s = baseCoeff K g ∧
      markedGenerator p 1 ^ s * f = markedGenerator p 0 ^ r * g := by
  obtain ⟨r, f, hf⟩ := chartFrac_exists_cleared p 0 x
  obtain ⟨s, g, hg⟩ := chartFrac_exists_cleared p 1 y
  have hxy := compatible_fraction_values p x y h
  refine ⟨r, s, f, g, hf, hg, IsFractionRing.injective (R K) (BaseFrac K) ?_⟩
  calc
    baseCoeff K (markedGenerator p 1 ^ s * f) =
        (chartFrac p 0 x * baseCoeff K (markedGenerator p 0) ^ r) *
          baseCoeff K (markedGenerator p 1) ^ s := by
      rw [map_mul, map_pow, ← hf, mul_comm]
    _ = (chartFrac p 1 y * baseCoeff K (markedGenerator p 1) ^ s) *
          baseCoeff K (markedGenerator p 0) ^ r := by rw [hxy]; ac_rfl
    _ = baseCoeff K (markedGenerator p 0 ^ r * g) := by rw [map_mul, map_pow, hg, mul_comm]

end
end EPIOneMarkedRees.Overlap.Fractions
