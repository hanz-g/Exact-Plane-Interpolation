import EPIPaperICriticalProjectiveCoordinatePowerDivisibility

/-! The finite support obstruction for the true two chart transition.
After clearing the z denominator, a surviving monomial x^u z^v can
be present on both sides only for v ≤ u < m. This lemma neither
assumes nor concludes global section descent. -/
namespace EPIPaperI.CriticalLaurentClearedSupport
open MvPolynomial
open EPIPaperI.CriticalProjectiveCoordinatePowerDivisibility
open scoped BigOperators

set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

abbrev ThickPlane (R : Type u) [CommRing R] := MvPolynomial (Fin 2) R
abbrev axisPowerIdeal (R : Type u) [CommRing R] (m : ℕ) : Ideal (ThickPlane R) :=
  (Ideal.span ({X (0 : Fin 2)} : Set (ThickPlane R))) ^ m

def oppositeClearedIndex (B : ℕ) (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (B + d 0 - d 1)

def oppositeClearedPolynomial (B : ℕ) (Q : ThickPlane R) : ThickPlane R :=
  ∑ d ∈ Q.support, monomial (oppositeClearedIndex B d) (Q.coeff d)

theorem opposite_cleared_coeff_eq_zero_of_outside_wedge
    (B : ℕ) (Q : ThickPlane R) (d : Fin 2 →₀ ℕ) (hd : d 0 < d 1) :
    (oppositeClearedPolynomial B Q).coeff (Finsupp.single 1 B + d) = 0 := by
  classical
  rw [oppositeClearedPolynomial, coeff_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [coeff_monomial]
  apply ite_eq_right
  intro hs
  have hs₀ := congrArg (fun e : Fin 2 →₀ ℕ => e 0) hs
  have hs₁ := congrArg (fun e : Fin 2 →₀ ℕ => e 1) hs
  have h₀ : s 0 = d 0 := by
    simpa [oppositeClearedIndex, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hs₀
  have h₁ : B + s 0 - s 1 = B + d 1 := by
    simpa [oppositeClearedIndex, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hs₁
  omega

theorem original_cleared_overlap_no_low_axis_outside_wedge (m B : ℕ) (P Q : ThickPlane R)
    (h : Ideal.Quotient.mk (axisPowerIdeal R m) ((X (1 : Fin 2)) ^ B * P) =
      Ideal.Quotient.mk (axisPowerIdeal R m) (oppositeClearedPolynomial B Q))
    (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) (hm : d 0 < m) :
    d 1 ≤ d 0 := by
  classical
  by_contra! hbad
  let W := (X (1 : Fin 2)) ^ B * P - oppositeClearedPolynomial B Q
  have hzero : Ideal.Quotient.mk (axisPowerIdeal R m) W = 0 := by
    change Ideal.Quotient.mk (axisPowerIdeal R m)
      ((X (1 : Fin 2)) ^ B * P - oppositeClearedPolynomial B Q) = 0
    rw [map_sub, h, sub_self]
  have hmem : W ∈ axisPowerIdeal R m := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  have hdiv : (X (0 : Fin 2)) ^ m ∣ W := by
    change W ∈ (Ideal.span ({X (0 : Fin 2)} : Set (ThickPlane R))) ^ m at hmem
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  let e := Finsupp.single (1 : Fin 2) B + d
  have he : W.coeff e = P.coeff d := by
    change (((X (1 : Fin 2)) ^ B * P) - oppositeClearedPolynomial B Q).coeff
      (Finsupp.single 1 B + d) = P.coeff d
    rw [AddMonoidAlgebra.coeff_sub_apply, X_pow_eq_monomial, coeff_monomial_mul, one_mul,
      opposite_cleared_coeff_eq_zero_of_outside_wedge B Q d hbad, sub_zero]
  have he' : e ∈ W.support := mem_support_iff.mpr (he.symm ▸ mem_support_iff.mp hd)
  have hm' := (coordinate_power_dvd_iff_support (0 : Fin 2) m W).mp hdiv e he'
  have hz : e 0 = d 0 := by
    simp [e, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  omega

end
end EPIPaperI.CriticalLaurentClearedSupport
