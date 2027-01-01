import EPIPaperICobleStandardBinaryProjDehom

/-! The inverse is ordinary evaluation at the literal normalized opposite
coordinate. The final public chart theorem and literal remain unchanged. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry HomogeneousLocalization
open scoped AlgebraicGeometry Polynomial

universe u
variable (D : Type u) [CommRing D]
attribute [local instance] MvPolynomial.gradedAlgebra

def standardBinaryHomogenizeChart (i : Fin 2) : D[X] →+* standardBinaryChartRing D i :=
  Polynomial.eval₂RingHom (algebraMap D (standardBinaryChartRing D i))
    (TauCeti.MvPolynomial.awayXRatio (R := D) i i.rev)

private theorem standardBinaryNormalize_surjective (i : Fin 2) :
    Function.Surjective (standardBinaryNormalize D i) := by
  rw [← AlgHom.range_eq_top]
  let n : Fin 2 → standardBinaryChartRing D i := TauCeti.MvPolynomial.awayXRatio (R := D) i
  change (MvPolynomial.aeval (R := D) n).range = ⊤
  exact (Algebra.adjoin_range_eq_range_aeval D n).symm.trans
    (TauCeti.MvPolynomial.adjoin_range_awayXRatio (R := D) i)

private theorem standardBinaryHomogenize_comp_eval (i : Fin 2) :
    (standardBinaryHomogenizeChart D i).comp (standardBinaryDehomEval D i) =
      (standardBinaryNormalize D i).toRingHom := by
  let H := standardBinaryChartRing D i
  let n : Fin 2 → H := TauCeti.MvPolynomial.awayXRatio (R := D) i
  let y : Fin 2 → D[X] := standardBinaryDehomCoordinates D i
  let b : D[X] →+* H := standardBinaryHomogenizeChart D i
  let p : MvPolynomial (Fin 2) D →+* D[X] := standardBinaryDehomEval D i
  apply MvPolynomial.ringHom_ext
  · intro z
    change b (p (MvPolynomial.C z)) = MvPolynomial.aeval (R := D) n (MvPolynomial.C z)
    exact (congrArg b (MvPolynomial.eval₂Hom_C Polynomial.C y z)).trans
      ((Polynomial.eval₂_C _ _).trans (MvPolynomial.aeval_C (f := n) z).symm)
  · intro j
    change b (p (MvPolynomial.X j)) = MvPolynomial.aeval (R := D) n (MvPolynomial.X j)
    have hj : j = i ∨ j = i.rev := by fin_cases i <;> fin_cases j <;> decide
    have hp : b (p (MvPolynomial.X j)) = b (y j) :=
      congrArg b (MvPolynomial.eval₂Hom_X' Polynomial.C y j)
    have hn : MvPolynomial.aeval (R := D) n (MvPolynomial.X j : MvPolynomial (Fin 2) D) = n j :=
      MvPolynomial.aeval_X (R := D) n j
    rcases hj with hji | hRev
    · have hy : y j = 1 := ite_eq_left hji
      have hr : n j = 1 := (congrArg n hji).trans
        (TauCeti.MvPolynomial.awayXRatio_self (R := D) i)
      exact hp.trans ((congrArg b hy).trans
        ((map_one b).trans (hr.symm.trans hn.symm)))
    · have hne : i.rev ≠ i := by fin_cases i <;> decide
      have hy : y j = Polynomial.X := (congrArg y hRev).trans (ite_eq_right hne)
      have hr : n j = n i.rev := congrArg n hRev
      exact hp.trans ((congrArg b hy).trans
        ((Polynomial.eval₂_X _ _).trans (hr.symm.trans hn.symm)))

theorem standardBinaryHomogenize_leftInverse (i : Fin 2) :
    Function.LeftInverse (standardBinaryHomogenizeChart D i) (standardBinaryDehom D i) := by
  intro z
  obtain ⟨p, rfl⟩ := standardBinaryNormalize_surjective D i z
  have hL := RingHom.congr_fun (standardBinaryDehom_comp_normalize D i) p
  have hR := RingHom.congr_fun (standardBinaryHomogenize_comp_eval D i) p
  exact (congrArg (standardBinaryHomogenizeChart D i) hL).trans hR

theorem standardBinaryHomogenize_rightInverse (i : Fin 2) :
    Function.RightInverse (standardBinaryHomogenizeChart D i) (standardBinaryDehom D i) := by
  have hh : (standardBinaryDehom D i).comp (standardBinaryHomogenizeChart D i) =
      RingHom.id (D[X]) := by
    apply Polynomial.ringHom_ext
    · intro z
      change standardBinaryDehom D i (standardBinaryHomogenizeChart D i (Polynomial.C z)) =
        Polynomial.C z
      exact (congrArg (standardBinaryDehom D i) (Polynomial.eval₂_C _ _)).trans
        (standardBinaryDehom_coeff D i z)
    · change standardBinaryDehom D i (standardBinaryHomogenizeChart D i Polynomial.X) =
        Polynomial.X
      exact (congrArg (standardBinaryDehom D i) (Polynomial.eval₂_X _ _)).trans
        (standardBinaryDehom_rev D i)
  exact RingHom.congr_fun hh

theorem standardBinaryChart_polynomial (i : Fin 2) :
    ∃ E : standardBinaryChartRing D i ≃+* D[X],
      (∀ c : D, E (algebraMap D (standardBinaryChartRing D i) c) = Polynomial.C c) ∧
      E (TauCeti.MvPolynomial.awayXRatio i i.rev) = Polynomial.X :=
  ⟨RingEquiv.ofBijective (standardBinaryDehom D i)
      ⟨(standardBinaryHomogenize_leftInverse D i).injective,
        (standardBinaryHomogenize_rightInverse D i).surjective⟩,
    standardBinaryDehom_coeff D i, standardBinaryDehom_rev D i⟩

end EPIPaperI.CobleSecondBlowupChart
