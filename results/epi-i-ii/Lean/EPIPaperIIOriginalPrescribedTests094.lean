import BiranIIOriginalTheoremTenOneNativeRigid

/-! Paper II, 10.1 and 10.3 on prescribed markings. Both rosters,
the coordinate presentation and the retained surface precede the tests. -/
namespace BiranII.PrescribedIndividual
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.Quartet EPI.Quartet.Cluster EPIShared.ActualAtSitesMatrix
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalIntrinsicChartData BiranII.OriginalIntrinsicRetainedNefData
open BiranII.OriginalNativeIndividualTestsOutput
open BiranII.OriginalFiniteFin3OrdinaryVeryGeneralHZero
open scoped AlgebraicGeometry BigOperators
open Classical
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]
attribute [local instance] MvPolynomial.gradedAlgebra

omit [CharZero k] in
theorem same_records {p : I ⊕ J → k × k} {C : Data p} {o : J → Cluster k}
    {keep : J → Bool} (G H : TestData C o keep) : G = H := by
  cases G
  cases H
  rfl

theorem ten_one_fixed (P : Labels I J → k × k) (hAll : ActualFin3AllSystems P)
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (keep : J → Bool) (hPolicy : Criteria.Policy o keep)
    (C : Data p) (G : TestData C o keep) (n : I → ℕ)
    (_hEvenHeight : ∀ j, (o j).v.core.even = true → 2 ≤ (o j).v.core.h)
    (hHeights : Criteria.Heights o)
    (hBudget : (((2*(∑ j, Criteria.near (o j).orders) + Criteria.total n +
      Criteria.count I keep + 4*Fintype.card (Odd o)) : ℕ) : ℝ) ≤
        Real.sqrt (Criteria.normSq (totalWeight n o) : ℝ)) :
      let Out := (originalFiniteProjectiveCenter P).blowup
      let _ : Out.Over (Spec (CommRingCat.of k)) :=
        ⟨(originalFiniteProjectiveCenter P).blowupToBase ≫
          Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)⟩
      G.tests n → Criteria.Simultaneous k (totalWeight n o) ∧
        ∀ D : ℕ, Module.finrank k Γ(originalFiniteProjectiveWeightedLine P
            (totalWeight n o) (D : ℤ),⊤) =
          (D+1)*(D+2)/2 -
            ∑ l : Labels I J, (totalWeight n o l)*((totalWeight n o l)+1)/2 := by
  classical
  intro Out ovOut hTests
  let _ : Out.Over (Spec (CommRingCat.of k)) := ovOut
  obtain ⟨H,hCriterion⟩ :=
    actual_original_intrinsic_retained_nef_data p hp C o keep hPolicy n hHeights hBudget
  rw [same_records H G] at hCriterion
  have hS := hCriterion hTests
  refine ⟨hS,?_⟩
  intro D
  have g : BiranII.genericExact k (totalWeight n o) (D+1) := by
    obtain ⟨f,hf,h⟩ := hS
    exact ⟨f,hf,fun t a => ⟨(h t a).1,(h t a).2 (D+1)⟩⟩
  simpa only [BiranII.jetLength,BiranII.tri_formula] using (hAll (totalWeight n o) D).2.2.2 g

theorem ten_three_fixed (P : Labels I J → k × k) (hAll : ActualFin3AllSystems P)
    (p : I ⊕ J → k × k) (hp : Function.Injective p)
    (o : J → Cluster k) (keep : J → Bool) (hPolicy : Criteria.Policy o keep)
    (C : Data p) (G : TestData C o keep) (n : I → ℕ)
    (hEven : ∀ j, (o j).v.core.even = true)
    (hPos : ∀ j, 0 < (o j).v.core.b)
    (hBudget : (((2*(∑ j, Criteria.near (o j).orders) + Criteria.total n +
      Criteria.count I keep) : ℕ) : ℝ) ≤
        Real.sqrt (Criteria.normSq (totalWeight n o) : ℝ)) :
      let Out := (originalFiniteProjectiveCenter P).blowup
      let _ : Out.Over (Spec (CommRingCat.of k)) :=
        ⟨(originalFiniteProjectiveCenter P).blowupToBase ≫
          Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)⟩
      (∀ S : Finset (Even o), G.geo n (orderAt o ∅ ∅ S) ∧
          G.geo (Criteria.above n) (Criteria.shiftMarks (orderAt o ∅ ∅ S) keep)) → Criteria.Simultaneous k (totalWeight n o) ∧
        ∀ D : ℕ, Module.finrank k Γ(originalFiniteProjectiveWeightedLine P
            (totalWeight n o) (D : ℤ),⊤) =
          (D+1)*(D+2)/2 -
            ∑ l : Labels I J, (totalWeight n o l)*((totalWeight n o l)+1)/2 := by
  classical
  intro Out ovOut hTests
  let _ : Out.Over (Spec (CommRingCat.of k)) := ovOut
  have hEvenHeight (j : J) (_hj : (o j).v.core.even = true) : 2 ≤ (o j).v.core.h := by
    have hb := hPos j
    have hh := (o j).v.core.half
    omega
  have hOddHeight : Criteria.Heights o := by
    intro j hj
    rw [hEven j] at hj
    contradiction
  let _ : IsEmpty (Odd o) := ⟨fun j => by
    have hj := j.property.1
    rw [hEven j.val] at hj
    contradiction⟩
  have hBudget' : (((2*(∑ j, Criteria.near (o j).orders) + Criteria.total n +
      Criteria.count I keep + 4*Fintype.card (Odd o)) : ℕ) : ℝ) ≤
      Real.sqrt (Criteria.normSq (totalWeight n o) : ℝ) := by
    simpa only [Fintype.card_eq_zero,Nat.mul_zero,Nat.add_zero] using hBudget
  have hEmpty (A : Finset (Odd o)) : A = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j => isEmptyElim j
  have hBoth : G.tests n := by
    refine ⟨?_,?_⟩
    · intro A S
      rw [hEmpty A]
      exact hTests S
    · intro B S
      rw [hEmpty B]
      exact hTests S
  exact ten_one_fixed P hAll p hp o keep hPolicy C G n hEvenHeight hOddHeight hBudget' hBoth

end
end BiranII.PrescribedIndividual
