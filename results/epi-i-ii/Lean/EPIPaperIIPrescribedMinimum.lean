import EPIPaperIIOddOriginalRank

/-! The minimum for the actual degree d is computed solely on the fixed directional systems of (7.6). -/
namespace EPI.Quartet.Cluster
noncomputable section
set_option autoImplicit false
open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter Module BiranII
open EPI.Plane EPIShared.ActualAtSitesMatrix
variable {K I J : Type*} [Field K] [CharZero K] (u : J ⊕ I → K × K)
  (n : J → ℕ) (q : I → Cluster K) (d : ℕ) [Fintype I] [Fintype J] [DecidableEq I]

def rankCuts : Set ℕ :=
  {a | ∃ X Y : Finset (Odd q), Disjoint X Y ∧
    (best u n q d ∅ ∅ - best u n q d X ∅) +
    (defect u n q d ∅ - defect u n q d Y) + spare (capacity q) X Y = a}

def rankBound := sInf (rankCuts u n q d)

def AllModifications (w : Arrangement q) : Prop :=
  let C := planeC u n (d+1)
  let F := planeF u (d+1)
  let p := rebase q w
  k C p F = best u n q d ∅ ∅ ∧ z C p F = defect u n q d ∅ ∧
  (∀ X : Finset (Odd q), kX C p F X = best u n q d X ∅) ∧
  (∀ Y : Finset (Odd q), zY C p F Y = defect u n q d Y)

theorem choose_modifications : ∃ w : Arrangement q, AllModifications u n q d w := by
  obtain ⟨w,h,t,a,b⟩ := realizes (planeC u n (d+1)) q (planeF u (d+1))
  refine ⟨w,?_,?_,?_,?_⟩
  · exact h.trans (best_eq u n q d _ _ (by simp)).symm
  · exact t.trans (defect_eq u n q d _).symm
  · exact fun X => (a X).trans (best_eq u n q d _ _ (by simp)).symm
  · exact fun Y => (b Y).trans (defect_eq u n q d _).symm

theorem same_cuts {w : Arrangement q} (r : AllModifications u n q d w) :
    possibleBounds (planeC u n (d+1)) (rebase q w) (planeF u (d+1)) = rankCuts u n q d := by
  obtain ⟨a,b,g,h⟩ := r
  ext j
  refine exists_congr fun X => exists_congr fun Y => and_congr_right fun _ => ?_
  unfold disjointBound
  rw [a,g X,b,h Y]
  rfl

theorem rank_minimum : IsLeast (rankCuts u n q d) (rankBound u n q d) := by
  obtain ⟨w,h⟩ := choose_modifications u n q d
  unfold rankBound
  rw [← same_cuts u n q d h]
  exact odd_minimum ..

end
end EPI.Quartet.Cluster
