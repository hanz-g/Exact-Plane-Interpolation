import EPIPaperIIPrescribedMinimum

/-! Paper II, Theorem 9.2 in the original plane model. The fixed-direction formula uses degree d, hence the strict jet cutoff is d + 1. -/
namespace EPI.Quartet.Cluster
noncomputable section
set_option autoImplicit false
open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter Module BiranII
open EPI.Plane EPIShared.ActualAtSitesMatrix
variable {K I J : Type*} [Field K] [CharZero K] (u : J ⊕ I → K × K)
  (n : J → ℕ) (q : I → Cluster K) (d : ℕ) [Fintype I] [Fintype J] [DecidableEq I]

theorem empty_odd [IsEmpty (Odd q)] :
    rankBound u n q d = 0 ∧
    (PolynomialTest u n q d ↔ min (best u n q d ∅ ∅) (defect u n q d ∅) = 0) := by
  constructor
  · exact Nat.eq_zero_of_le_zero ((rank_minimum u n q d).2
      ⟨∅,∅,by simp,by simp [spare]⟩)
  unfold PolynomialTest
  constructor
  · intro h
    have a := h ∅ ∅ (by simp)
    simp only [spare,Finset.univ_eq_empty,Finset.empty_sdiff,Finset.sum_empty] at a
    omega
  intro h X Y _
  have f (Z : Finset (Odd q)) : Z = ∅ := Finset.eq_empty_of_forall_notMem fun i _ => isEmptyElim i
  rw [f X,f Y]
  omega

theorem original_odd_rank (e : Function.Injective u) (w : Arrangement q)
    (h : AllModifications u n q d w) :
    let a := rankBound u n q d
    let p := rebase q w
    ∃ (r : ∀ i, Motion (p i)) (s : I → Scale K),
      (∀ j, Retains (r j)) ∧
      (∀ j, (q j).v.core.even = true → r j = Motion.stay (p j)) ∧
      a ≤ firstRank (aligned (planeC u n (d+1)) p (planeF u (d+1)) r s) ∧
      principalOn (chartEval affineEvaluation)
        (fun x : Labels J I → K × K => Function.Injective x ∧
          planeDim (totalWeight n q) x (d+1) + a ≤ best u n q d ∅ ∅ ∧
          coker (atSites (totalWeight n q) x (d+1)) + a ≤ defect u n q d ∅) := by
  have eq : oddMinimum (planeC u n (d+1)) (rebase q w) (planeF u (d+1)) =
      rankBound u n q d := congrArg sInf (same_cuts u n q d h)
  obtain ⟨r,s,l,m,a,b⟩ := odd_open_dimensions u n (rebase q w) (d+1) e
  obtain ⟨hk,hz,_⟩ := h
  rw [eq] at a b
  rw [hk,hz] at b
  exact ⟨r,s,l,m,a,b⟩

theorem theorem_nine_two (e : Function.Injective u) :
    IsLeast (rankCuts u n q d) (rankBound u n q d) ∧
    (∃ w : Arrangement q, AllModifications u n q d w) ∧
    (∀ w : Arrangement q, AllModifications u n q d w →
      ∃ (r : ∀ i, Motion (rebase q w i)) (s : I → Scale K),
        (∀ j, Retains (r j)) ∧
        (∀ j, (q j).v.core.even = true → r j = Motion.stay (rebase q w j)) ∧
        rankBound u n q d ≤
          firstRank (aligned (planeC u n (d+1)) (rebase q w) (planeF u (d+1)) r s) ∧
        principalOn (chartEval affineEvaluation)
          (fun x : Labels J I → K × K => Function.Injective x ∧
            planeDim (totalWeight n q) x (d+1) + rankBound u n q d ≤ best u n q d ∅ ∅ ∧
            coker (atSites (totalWeight n q) x (d+1)) + rankBound u n q d ≤ defect u n q d ∅)) ∧
    (PolynomialTest u n q d → ∀ (L : Type*) [Field L] [CharZero L],
      genericExact L (totalWeight n q) (d+1)) :=
  ⟨rank_minimum ..,choose_modifications ..,original_odd_rank u n q d e,fun h L _ _ =>
    polynomial_gluing u n q d e h L⟩

end
end EPI.Quartet.Cluster
