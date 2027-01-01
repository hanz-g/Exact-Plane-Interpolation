import EPI.ExplicitBall

/-! An explicit degree bound in terms of the number of retained points and a common Euclidean nef radius. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
namespace Explicit

variable {K I J : Type*} [Field K] [CharZero K] [Fintype J] [Fintype I]
  (u : J ⊕ I → K × K) (f : I → Cluster K)
  {ε β ρ : ℝ} (L : Type*) [Field L] [CharZero L]

theorem chart_test (hp : Function.Injective u) (n : J → ℕ) (q : I → Cluster K)
    (e : agrees u f q) (a : Parameters u f (transform (unit (totalWeight n q))) ε β ρ)
    (g : limit J I ε β ρ < Asymptotic.radius (totalWeight n q)) :
    Simultaneous L (totalWeight n q) := by
  obtain ⟨i,j,b⟩ := a.positive
  obtain ⟨p,t,d,y⟩ := split_bound _ i j g
  have k := (height_ok n q p (fun i => t.trans_le (a.weights i))).2
  have v := pay n q rfl p ((add_le_add_left (lower_cost n q p) _).trans_lt
      (show cost (directionAt n q _) + _ < 1 from by
        have m := a.margin
        unfold directionAt
        unfold unit at m
        linarith))
  have r := (isometry _).trans (unit_square _ p)
  exact individual_tests u n q (retain I) hp k v
    (all_tests _ _ _ (perturbed_test n q u f e p b a.small y r a.nef)) L

theorem at_scale (hp : Function.Injective u) (m : Labels J I → ℕ)
    (a : Parameters u f (transform (unit m)) ε β ρ)
    (g : limit J I ε β ρ < Asymptotic.radius m) :
    Simultaneous L m := by
  obtain ⟨e,j⟩ := global_orientation m
  let w := m ∘ e.val
  have eq : Asymptotic.radius w = Asymptotic.radius m := reindex_radius ..
  have h : Parameters u f (transform (unit w)) ε β ρ := by
    rw [show unit w = unit m ∘ e.val from reindex_unit ..,e.property]
    exact a
  have p : 0 < Asymptotic.radius w := eq.symm ▸
    (split_bound _ a.positive.1 a.positive.2.1 g).1
  have z := fun i => h.positive.1.trans_le (h.weights i)
  choose v k using fun i => diagram_of_oriented _ (j i) (balanced w i (z i) p)
  obtain ⟨q,b,t⟩ := realize_all u f v
  let n := fun j => w (.inl j)
  have d : totalWeight n q = w := by
    funext l
    rcases l with j|⟨i,r⟩
    · rfl
    · simp only [totalWeight,b,k]
      rfl
  apply reindex_exact e.val m
  change Simultaneous L w
  rw [← d]
  exact chart_test u f L hp _ _ t (by rw [d];exact h) (by rw [d,eq];exact g)

end Explicit

end
end EPI.Quartet.Asymptotic
