import EPI.CriteriaTest

/-! All degrees in Theorem 10.1 from the two endpoint implications.
Alternatively verify just two cutoff dimensions on each member of the finite list. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision EPIShared.ActualAtSitesMatrix
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J] [DecidableEq I]
  (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d p : ℕ)
  (X Y : Finset (Odd q)) (S T : Finset (Even q))

def TwoRanks (w : I → Orders) : Prop :=
  FiniteTests (dimensions u n q w) (jetLength (vector n w)) (normSq (vector n w))
    (total (vector n w)) p

omit [DecidableEq I] in
theorem test_of_two (a : Lists q (TwoRanks u n q p)) :
    Lists q (Controlled u n q p) := by
  refine ⟨fun X S => ?_, fun Y T => ?_⟩
  · exact from_finite u n q _ (length_identity _) (a.1 X S)
  · exact from_finite u n q _ (length_identity _) (a.2 Y T)

theorem all_degrees (e : Function.Injective u) (g : Heights q) (v : Numerical n q p)
    (a : Lists q (Controlled u n q p)) (L : Type*) [Field L] [CharZero L] :
    ∀ d : ℕ, genericExact L (totalWeight n q) (d+1) :=
  fun d => polynomial_gluing u n q d e (numerical_test u n q d p g v a) L

theorem finite_criterion (e : Function.Injective u) (g : Heights q) (v : Numerical n q p)
    (a : Lists q (TwoRanks u n q p)) (L : Type*) [Field L] [CharZero L] :
    ∀ d : ℕ, genericExact L (totalWeight n q) (d+1) :=
  all_degrees u n q p e g v (test_of_two u n q p a) L

end
end EPI.Quartet.Criteria
