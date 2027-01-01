import EPIIOrderedIndependentLaurentCoefficient

namespace EPI.Polar.IndependentLaurent.Literal
open EPI.Polar.IndependentLaurent Matrix
set_option autoImplicit false
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- The literal original independent-rate determinant and simultaneous
formal-parameter coefficient, in the actual ordered slot roster. -/
theorem literal_ordered_independent_laurent_coefficient
    (a b : I → ℕ) (h : a ≤ b)
    (A : Matrix (Σ i, Fin (a i)) (Σ i, Fin (b i)) (MvPowerSeries I K))
    (B : Matrix (Σ i, Fin (b i)) (Σ i, Fin (a i)) (MvPowerSeries I K))
    (c : (Σ i, Fin (b i)) → ℕ)
    (hStrict : ∀ i (x y : Fin (b i)), x.val < a i → a i ≤ y.val →
      c ⟨i, x⟩ < c ⟨i, y⟩) :
    MvPowerSeries.coeff
      (pushExponent (fun j => Finsupp.single j.1 (c j)) (prefixExponent a b h))
      ((Matrix.of (fun u v => ∑ j : Σ i, Fin (b i),
        MvPolynomial.C (A u j) *
          MvPolynomial.monomial (Finsupp.single j.1 1)
            (MvPowerSeries.monomial (Finsupp.single j.1 (c j)) 1) *
          MvPolynomial.C (B j v))).det.coeff
        (pushExponent (fun j : Σ i, Fin (b i) => Finsupp.single j.1 1) (prefixExponent a b h))) =
      ((A.submatrix id (prefixRoster a b h)).map MvPowerSeries.constantCoeff).det *
      ((B.submatrix (prefixRoster a b h) id).map MvPowerSeries.constantCoeff).det :=
  ordered_independent_extremal_coefficient a b h A B c hStrict

/-- Rank of the literal actual selected square minor, after keeping the
independent rate and Laurent variables separate. -/
theorem literal_ordered_independent_laurent_rank
    (a b : I → ℕ) (h : a ≤ b)
    (A : Matrix (Σ i, Fin (a i)) (Σ i, Fin (b i)) (MvPowerSeries I K))
    (B : Matrix (Σ i, Fin (b i)) (Σ i, Fin (a i)) (MvPowerSeries I K))
    (c : (Σ i, Fin (b i)) → ℕ)
    (hStrict : ∀ i (x y : Fin (b i)), x.val < a i → a i ≤ y.val →
      c ⟨i, x⟩ < c ⟨i, y⟩)
    (hA : ((A.submatrix id (prefixRoster a b h)).map MvPowerSeries.constantCoeff).det ≠ 0)
    (hB : ((B.submatrix (prefixRoster a b h) id).map MvPowerSeries.constantCoeff).det ≠ 0) :
    (Matrix.of (fun u v => ∑ j : Σ i, Fin (b i),
        MvPolynomial.C (A u j) *
          MvPolynomial.monomial (Finsupp.single j.1 1)
            (MvPowerSeries.monomial (Finsupp.single j.1 (c j)) 1) *
          MvPolynomial.C (B j v))).det ≠ 0 ∧
      Fintype.card (Σ i, Fin (a i)) ≤
      (Matrix.of (fun u v => ∑ j : Σ i, Fin (b i),
        MvPolynomial.C (A u j) *
          MvPolynomial.monomial (Finsupp.single j.1 1)
            (MvPowerSeries.monomial (Finsupp.single j.1 (c j)) 1) *
          MvPolynomial.C (B j v))).rank := by
  have hr := ordered_independent_extremal_rank a b h A B c hStrict hA hB
  exact ⟨hr.1,le_of_eq hr.2.symm⟩

end
end EPI.Polar.IndependentLaurent.Literal
