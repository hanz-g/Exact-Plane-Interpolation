import EPI.NearCost

/-! One minimizing order works for both halves of the residual cluster.
The minimization is over the entire closed interval from zero to the ordinary valuation. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine

variable {w v a b : Orders} {i j n : ℕ}

def Stops (v a b : Orders) (i : ℕ) : Prop :=
  v.l ≤ i ∨ (a.l-i) + (b.l-i) ≤ slopes a v (i+1) + slopes b v (i+1)

theorem minimizes (jv : j ≤ v.l)
    (lo : ∀ k < i, slopes a v (k+1) ≤ a.l-k)
    (hi : ∀ k, i ≤ k → k < v.l → a.l-k ≤ slopes a v (k+1)) :
    cost a v i ≤ cost a v j := by
  rcases le_total j i with h|h
  · clear hi
    induction i,h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      have e := ih (fun k r => lo k (by omega))
      have b := lo i (by omega)
      have y := increment a v i
      unfold cost at *
      omega
  · induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      have e := ih (by omega)
      have b := hi j h (by omega)
      have y := increment a v j
      unfold cost at *
      omega

theorem Split.minimum (p : Split w v a b) :
    ∃ i ≤ v.l, (∀ j ≤ v.l, cost a v i ≤ cost a v j) ∧
      (∀ j ≤ v.l, cost b v i ≤ cost b v j) := by
  classical
  have r : ∃ i, Stops v a b i := ⟨v.l,Or.inl le_rfl⟩
  let i := Nat.find r
  have s : Stops v a b i := Nat.find_spec r
  have lo (k) (h : k < i) :
      slopes a v (k+1) ≤ a.l-k ∧ slopes b v (k+1) ≤ b.l-k := by
    have j := Nat.find_min r h
    rw [Stops,not_or,not_le] at j
    exact compare (p.every _) (p.central _) (le_of_not_ge j.2)
  have hi (k) (h : i ≤ k) (t : k < v.l) :
      a.l-k ≤ slopes a v (k+1) ∧ b.l-k ≤ slopes b v (k+1) := by
    have y := s.resolve_left (by omega : ¬ v.l ≤ i)
    have u := Nat.add_le_add_right h 1
    have z := slopes_mono a v u
    have q := slopes_mono b v u
    exact compare (p.central _) (p.every _) (by omega)
  exact ⟨i,Nat.find_min' r (Or.inl le_rfl : Stops v a b v.l),
    fun _ j => minimizes j (fun _ h => (lo _ h).1) (fun _ h t => (hi _ h t).1),
    fun _ j => minimizes j (fun _ h => (lo _ h).2) (fun _ h t => (hi _ h t).2)⟩

end
end EPI.Adjoint.Near
