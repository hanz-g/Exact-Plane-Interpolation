import EPIIIndependentLaurentSlotCoefficient
import EPIIIndependentLaurentPrefixCosts
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Exact independent Laurent coefficient after each label's explicit
negative powers have been cleared. The ordered prefix is now derived from
strict weights; all three independent ingredients are bound to the same
actual matrix of regular factors. -/
namespace EPI.Polar.IndependentLaurent
open EPI.Polar.IndependentSlots Matrix Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Actual independent rate matrix, not a rank specialization. The rate
variable for label i is separate from its multivariate formal variable;
δ powers are in the coefficient ring. -/
def rawRateMatrix {a b : I → ℕ}
    (A : Matrix (Σ i, Fin (a i)) (Σ i, Fin (b i)) (MvPowerSeries I K))
    (B : Matrix (Σ i, Fin (b i)) (Σ i, Fin (a i)) (MvPowerSeries I K))
    (c : (Σ i, Fin (b i)) → ℕ) :
    Matrix (Σ i, Fin (a i)) (Σ i, Fin (a i)) (MvPolynomial I (MvPowerSeries I K)) :=
  Matrix.of fun u v => ∑ j,
    MvPolynomial.C (A u j) *
      MvPolynomial.monomial (Finsupp.single j.1 1)
        (MvPowerSeries.monomial (Finsupp.single j.1 (c j)) 1) *
      MvPolynomial.C (B j v)

/-- Entrywise actual substitution in the same independent-tag matrix. -/
theorem rawRateMatrix_eq {a b : I → ℕ}
    (A : Matrix (Σ i, Fin (a i)) (Σ i, Fin (b i)) (MvPowerSeries I K))
    (B : Matrix (Σ i, Fin (b i)) (Σ i, Fin (a i)) (MvPowerSeries I K))
    (c : (Σ i, Fin (b i)) → ℕ) :
    (weightedSubstitution (K := K) (fun j : Σ i, Fin (b i) => Finsupp.single j.1 1)
      (fun j => Finsupp.single j.1 (c j))).toRingHom.mapMatrix (slotMatrix A B) =
      rawRateMatrix A B c := by
  classical
  let r : (Σ i, Fin (b i)) → I →₀ ℕ := fun j => Finsupp.single j.1 1
  let w : (Σ i, Fin (b i)) → I →₀ ℕ := fun j => Finsupp.single j.1 (c j)
  let F := weightedSubstitution (K := K) r w
  apply Matrix.ext
  intro u v
  change F (slotMatrix A B u v) = ∑ j,
    MvPolynomial.C (A u j) *
      MvPolynomial.monomial (r j) (MvPowerSeries.monomial (w j) 1) *
      MvPolynomial.C (B j v)
  have hC (x : MvPowerSeries I K) : F (MvPolynomial.C x) = MvPolynomial.C x := by
    simp [F, weightedSubstitution]
  have hX (j : Σ i, Fin (b i)) : F (MvPolynomial.X j) =
      MvPolynomial.monomial (r j) (MvPowerSeries.monomial (w j) 1) := by
    simp [F, weightedSubstitution]
  rw [slot_apply, map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul, map_mul, hC, hX, hC]

/-- Paper II 9.4 independent coefficient: exact selected prefix coefficient
in the actual formal rate matrix equals the product of the two selected
limiting determinants. This is a coefficient identity, not just nonzero
rank, and does not assume the limiting determinants are nonzero. -/
theorem ordered_independent_extremal_coefficient
    (a b : I → ℕ) (h : a ≤ b)
    (A : Matrix (Σ i, Fin (a i)) (Σ i, Fin (b i)) (MvPowerSeries I K))
    (B : Matrix (Σ i, Fin (b i)) (Σ i, Fin (a i)) (MvPowerSeries I K))
    (c : (Σ i, Fin (b i)) → ℕ)
    (hStrict : ∀ i (x y : Fin (b i)), x.val < a i → a i ≤ y.val →
      c ⟨i, x⟩ < c ⟨i, y⟩) :
    MvPowerSeries.coeff
      (pushExponent (fun j => Finsupp.single j.1 (c j)) (prefixExponent a b h))
      ((rawRateMatrix A B c).det.coeff
        (pushExponent (fun j => Finsupp.single j.1 1) (prefixExponent a b h))) =
      ((A.submatrix id (prefixRoster a b h)).map MvPowerSeries.constantCoeff).det *
      ((B.submatrix (prefixRoster a b h) id).map MvPowerSeries.constantCoeff).det := by
  classical
  let : IsDomain (MvPowerSeries I K) := NoZeroDivisors.to_isDomain _
  let P := (slotMatrix A B).det
  let e := prefixRoster a b h
  let s := prefixExponent a b h
  let r : (Σ i, Fin (b i)) → I →₀ ℕ := fun j => Finsupp.single j.1 1
  let w : (Σ i, Fin (b i)) → I →₀ ℕ := fun j => Finsupp.single j.1 (c j)
  have hDet : (rawRateMatrix A B c).det = weightedSubstitution r w P := by
    change (rawRateMatrix A B c).det =
      (weightedSubstitution r w).toRingHom ((slotMatrix A B).det)
    rw [RingHom.map_det, rawRateMatrix_eq A B c]
  rw [hDet]
  change MvPowerSeries.coeff (pushExponent w s)
      ((weightedSubstitution r w P).coeff (pushExponent r s)) =
    ((A.submatrix id e).map MvPowerSeries.constantCoeff).det *
      ((B.submatrix e id).map MvPowerSeries.constantCoeff).det
  have hS : s = (allOnce (Σ i, Fin (a i))).mapDomain e := rfl
  have hSelect : P.coeff s = (A.submatrix id e).det * (B.submatrix e id).det := by
    rw [hS]
    exact selected_slot_coefficient A B e (prefixRoster_injective a b h)
  have hUnique : ∀ d ∈ P.support, pushExponent r d = pushExponent r s →
      pushExponent w d ≤ pushExponent w s → d = s := by
    intro d hd hRates hWeights
    have hn : (slotMatrix A B).det.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    exact ordered_prefix_unique a b h c d
      (nonzero_coefficient_squarefree A B d hn).2 hRates hWeights hStrict
  have hCoeff : MvPowerSeries.coeff (pushExponent w s)
      ((weightedSubstitution r w P).coeff (pushExponent r s)) =
      MvPowerSeries.constantCoeff (P.coeff s) := by
    by_cases hs : s ∈ P.support
    · exact unique_minimum_coefficient P r w s hs hUnique
    · have hz : P.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [nested_coefficient, hz, map_zero]
      apply sum_eq_zero
      intro d hd
      by_cases hr : pushExponent r d = pushExponent r s
      · by_cases hw : pushExponent w d ≤ pushExponent w s
        · have heq := hUnique d hd hr hw
          exact (hs (heq ▸ hd)).elim
        · simp [hr, hw]
      · simp [hr]
  rw [hCoeff, hSelect, map_mul]
  let C₀ : MvPowerSeries I K →+* K := MvPowerSeries.constantCoeff
  let S : Matrix (Σ i, Fin (a i)) (Σ i, Fin (a i)) (MvPowerSeries I K) :=
    A.submatrix id e
  let T : Matrix (Σ i, Fin (a i)) (Σ i, Fin (a i)) (MvPowerSeries I K) :=
    B.submatrix e id
  have hS' : C₀ S.det = (S.map C₀).det := RingHom.map_det C₀ S
  have hT' : C₀ T.det = (T.map C₀).det := RingHom.map_det C₀ T
  change C₀ S.det * C₀ T.det = (S.map C₀).det * (T.map C₀).det
  exact congrArg₂ (· * ·) hS' hT'

/-- Two nonzero selected residue determinants give a nonzero actual
formal minor, of full exterior degree. This is the rank consequence
of the exact independent coefficient, without specializing the
independent parameters to a common parameter. -/
theorem ordered_independent_extremal_rank
    (a b : I → ℕ) (h : a ≤ b)
    (A : Matrix (Σ i, Fin (a i)) (Σ i, Fin (b i)) (MvPowerSeries I K))
    (B : Matrix (Σ i, Fin (b i)) (Σ i, Fin (a i)) (MvPowerSeries I K))
    (c : (Σ i, Fin (b i)) → ℕ)
    (hStrict : ∀ i (x y : Fin (b i)), x.val < a i → a i ≤ y.val →
      c ⟨i, x⟩ < c ⟨i, y⟩)
    (hA : ((A.submatrix id (prefixRoster a b h)).map MvPowerSeries.constantCoeff).det ≠ 0)
    (hB : ((B.submatrix (prefixRoster a b h) id).map MvPowerSeries.constantCoeff).det ≠ 0) :
    (rawRateMatrix A B c).det ≠ 0 ∧
      (rawRateMatrix A B c).rank = Fintype.card (Σ i, Fin (a i)) := by
  let : IsDomain (MvPowerSeries I K) := NoZeroDivisors.to_isDomain _
  have hCoeff := ordered_independent_extremal_coefficient a b h A B c hStrict
  have hn : (rawRateMatrix A B c).det ≠ 0 := by
    intro hZero
    apply mul_ne_zero hA hB
    calc
      _ = _ := hCoeff.symm
      _ = 0 := by simp [hZero]
  exact ⟨hn, Matrix.rank_of_det_ne_zero hn⟩

end
end EPI.Polar.IndependentLaurent
