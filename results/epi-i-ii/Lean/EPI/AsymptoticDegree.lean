import EPI.AsymptoticRelabel

/-! Part II, Theorem 11.1, v=1. One threshold for a compact set. There is no sign, order, parity or chamber input on integer lists. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]

theorem on_compacts (u : J ⊕ I → K × K) (f : I → Cluster K)
    (hp : Function.Injective u) {Q : Set (Input J I)}
    (c : IsCompact Q) (h : ∀ x ∈ Q, DegreeCase x ∧ Neighborhood u f (transform x))
    (L : Type*) [Field L] [CharZero L] :
    ∃ M : ℝ, 0 < M ∧ ∀ m : Labels J I → ℕ,
      unit m ∈ Q → M ≤ radius m → Simultaneous L m := by
  obtain ⟨M,H⟩ := for_diagrams u f hp (orbit_compact c) (orbit_conditions h) L
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left ..),fun m a b => ?_⟩
  obtain ⟨e,j⟩ := global_orientation m
  let w := m ∘ e.val
  have wo : unit w ∈ orbit Q := by
    rw [show unit w = unit m ∘ e.val from reindex_unit ..]
    exact Set.mem_iUnion.mpr ⟨e,unit m,a,rfl⟩
  have eq : radius w = radius m := reindex_radius ..
  have z : 0 < radius w := by rw [eq]; exact (zero_lt_one.trans_le ((le_max_left ..).trans b))
  have y := (orbit_conditions h _ wo).1
  choose v k using fun i => diagram_of_oriented _ (j i) (balanced w i (y.positive i) z)
  let q := fun i => {f i with v := v i}
  have g : totalWeight (fun j => w (.inl j)) q = w := by
    funext l
    rcases l with i|⟨i,t⟩
    · rfl
    · exact congrFun (k i) t
  apply reindex_exact e.val m
  change Simultaneous L w
  have T := H (fun j => w (.inl j)) q
  rw [g] at T
  exact T wo (eq.symm ▸ ((le_max_right 1 M).trans b))

theorem degree_variation (u : J ⊕ I → K × K) (f : I → Cluster K)
    (hp : Function.Injective u) {Q : Set (Input J I)} (c : IsCompact Q)
    (s : ∀ x ∈ Q, countSq x = 1)
    (e : ∀ x ∈ Q, ∀ i, 0 < excess (transform x) i)
    (g : ∀ x ∈ Q, kappa (transform x) + 2 < ∑ i, excess (transform x) i)
    (h : ∀ x ∈ Q, Neighborhood u f (transform x))
    (L : Type*) [Field L] [CharZero L] :
    ∃ M : ℝ, 0 < M ∧ ∀ m : Labels J I → ℕ,
      unit m ∈ Q → M ≤ radius m → Simultaneous L m :=
  on_compacts u f hp c (fun x a => ⟨⟨s x a,e x a,g x a⟩,h x a⟩) L

end
end EPI.Quartet.Asymptotic
