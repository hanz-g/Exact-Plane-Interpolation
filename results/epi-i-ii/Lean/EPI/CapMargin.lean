import EPI.CapRange

/-! The corollary's strict margin holds with v=1 for all residues of the number of marks. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
open EPI.Quartet.Asymptotic
namespace Cap

variable {J : Type*} [Fintype J] {b : ℕ} {x : Input J (Fin b)}

theorem margin (x : Input J (Fin b)) (e : Sorted x) (r : Fintype.card J ≤ 3)
    (k : 0 < b) (p : ∀ i, 0 < x i) (a : ∀ i, 3*x i < 1) :
    cost (transform x) < 1 := by
  let i : Fin b := ⟨0,k⟩
  let j : Fin b := ⟨b-1,by omega⟩
  have h (l : Fin b) : row x l 3 ≤ row x l 0 := e.withinRows _ (by decide)
  have hi (l : Fin b) : row x l 0 ≤ row x i 0 := by
    by_cases v : i = l
    · rw [v]
    exact (e.between i l (by have : i.val = 0 := rfl; omega)).trans (h i)
  have lo (l : Fin b) : row x j 3 ≤ row x l 3 := by
    by_cases v : j = l
    · rw [v]
    exact (h j).trans (e.between l j (by have : j.val = b-1 := rfl; omega))
  exact (telescoping e r (m:=row x j 3) (p _).le ((h j).trans (hi j))
    hi lo (e.tail j)).trans_lt (a _)

theorem cost_lt (h : Inside x) (e : Sorted x)
    (r : Fintype.card J ≤ 3) (k : 35 ≤ Fintype.card (Labels J (Fin b))) :
    cost (transform x) < 1 := by
  have a := k
  simp [Labels] at a
  exact margin _ e r (by omega) (positive h) (third h k)

theorem degree_condition (h : Inside x) (e : Sorted x)
    (r : Fintype.card J ≤ 3) (k : 35 ≤ Fintype.card (Labels J (Fin b))) :
    DegreeCase x := by
  refine ⟨h.sphere,height h e.withinRows,?_⟩
  linarith [cost_lt h e r k,budget_eq (transform x)]

end Cap

end
end EPI.Quartet.Asymptotic
