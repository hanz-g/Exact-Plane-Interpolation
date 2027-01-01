import EPI.CriteriaWitness

/-! Part II §10.3 and retained §11.3: failure of the literal (9.1)
forces two special maximizing systems. This extracts exactly the
nonspecial part of the already proved Criteria.rank_cases argument,
without a numerical budget, nef assumption or section estimate.
The actual plane polynomial systems and their original maxima are
not replaced by arbitrary rank data. -/
namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open EPI.Collision EPIShared.ActualAtSitesMatrix
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J] [DecidableEq I]

theorem actual_polynomial_test_failure_two_special_maxima
    (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d : ℕ)
    (hHeights : Heights q) (hFail : ¬ PolynomialTest u n q d) :
    ∃ (X Y : Finset (Odd q)) (S T : Finset (Even q)),
      Disjoint X Y ∧
      max (originalK u n q d) (originalZ u n q d) + spare (capacity q) X Y <
        best u n q d X ∅ + defect u n q d Y ∧
      dimensions u n q (minus q X S) (d+1) =
        best u n q d X ∅ + fee q S ∧
      dimensions u n q (plus q Y T) (d+1) =
        best u n q d ∅ Y + fee q T ∧
      spare (capacity q) X Y < min (best u n q d X ∅) (defect u n q d Y) ∧
      0 < dimensions u n q (minus q X S) (d+1) ∧
      0 < dimensions u n q (minus q X S) (d+1) +
        jetLength (vector n (minus q X S)) - tri (d+1) ∧
      0 < dimensions u n q (plus q Y T) (d+1) ∧
      0 < dimensions u n q (plus q Y T) (d+1) +
        jetLength (vector n (plus q Y T)) - tri (d+1) := by
  classical
  unfold PolynomialTest at hFail
  push Not at hFail
  obtain ⟨X,Y,hXY,hBad⟩ := hFail
  have hBad' : max (originalK u n q d) (originalZ u n q d) +
      spare (capacity q) X Y < best u n q d X ∅ + defect u n q d Y := by omega
  obtain ⟨S,T,hMinus,hPlus⟩ := choose_maxima u n q d X Y
  have hIndex := initial u n q d
  obtain ⟨hK,hZ⟩ := monotone u n q d X Y
  obtain ⟨hL₁,hL₂⟩ := lengths n q X Y S T hHeights hXY
  have hDef : defect u n q d Y = best u n q d ∅ Y +
      jetLength (totalWeight n q) - (tri (d+1) + inserted q Y) := rfl
  refine ⟨X,Y,S,T,hXY,hBad',hMinus,hPlus,?_,?_,?_,?_,?_⟩ <;> omega

end
end EPI.Quartet.Criteria
