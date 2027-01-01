import EPI.CriteriaWitness

/-! The paired special maximizers satisfy the disjoint-subset inequality.
The other cases use only the index and the two individual upper bounds. -/

namespace EPI.Quartet.Criteria
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false

open EPI.Collision EPIShared.ActualAtSitesMatrix
variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J] [DecidableEq I]
  (u : J ⊕ I → K × K) (n : J → ℕ) (q : I → Cluster K) (d p : ℕ)
  (X Y : Finset (Odd q)) (S T : Finset (Even q))

def Controlled (w : I → Orders) : Prop :=
  Tests (dimensions u n q w) (jetLength (vector n w)) (normSq (vector n w))
    (total (vector n w)) p

def Lists (R : (I → Orders) → Prop) : Prop :=
  (∀ X S, R (minus q X S)) ∧ (∀ Y T, R (plus q Y T))

theorem odd_inequality (g : Heights q) (h : Disjoint X Y) (v : Numerical n q p)
    (a : Controlled u n q p (minus q X S)) (b : Controlled u n q p (plus q Y T))
    (r : dimensions u n q (minus q X S) (d+1) = best u n q d X ∅ + fee q S)
    (t : dimensions u n q (plus q Y T) (d+1) = best u n q d ∅ Y + fee q T) :
    best u n q d X ∅ + defect u n q d Y ≤
      max (originalK u n q d) (originalZ u n q d) + spare (capacity q) X Y := by
  obtain ⟨l,m⟩ := lengths n q X Y S T g h
  obtain ⟨x,y⟩ := monotone u n q d X Y
  refine rank_cases (initial u n q d) x y
    (a:=best u n q d ∅ Y) (b:=inserted q Y) rfl l m ?_
  rw [← r,← t]
  intro i j k w
  exact combine_estimates (length_identity _) (length_identity _)
    (fun _ _ ha hb => summed_bound n q X Y S T g h v ha hb)
    (Tests.bound a (leading_growth ..) ⟨i,j⟩) (Tests.bound b (leading_growth ..) ⟨k,w⟩)

theorem numerical_test (g : Heights q) (v : Numerical n q p)
    (a : Lists q (Controlled u n q p)) :
    PolynomialTest u n q d := by
  intro X Y h
  obtain ⟨S,T,r,t⟩ := choose_maxima u n q d X Y
  exact odd_inequality u n q d p X Y S T g h v (a.1 X S) (a.2 Y T) r t

end
end EPI.Quartet.Criteria
