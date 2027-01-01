import EPI.AsymptoticLists

/-! The degree-variation branch of Theorem 11.1 for growing families with fixed directions. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology

variable {K I J A : Type*} [Field K] [CharZero K] [Fintype J] [Fintype I]
  {u : J ⊕ I → K × K} {f : I → Cluster K} {x : Input J I} {l : Filter A}
  {n : A → J → ℕ} {q : A → I → Cluster K} {R : A → ℝ}

variable (L : Type*) [Field L] [CharZero L]

theorem degree_case (hp : Function.Injective u) (e : ∀ i, agrees u f (q i))
    (a : Tendsto (fun i => unit (totalWeight (n i) (q i))) l (𝓝 x))
    (b : Tendsto (fun i => radius (totalWeight (n i) (q i))) l atTop)
    (y : DegreeCase x) (h : Neighborhood u f (transform x)) :
    ∀ᶠ i in l, Simultaneous L (totalWeight (n i) (q i)) := by
  let r := fun i => radius (totalWeight (n i) (q i))
  let z := fun i => ray (r i) (vector (n i) (plain (q i)))
  have d : Tendsto z l (𝓝 (transform x)) := plain_limit a b
  have m := all_near e d b ((isometry x).trans y.sphere) h
  have g : ∀ᶠ i in l, ∀ j, 4 / r i < excess (z i) j := by
    apply eventually_all.mpr
    intro j
    exact (negligible b 4).eventually_lt
      ((continuous_excess j).continuousAt.tendsto.comp d) (y.positive j)
  have v := ((continuous_cost.continuousAt.tendsto.comp d).add
    (negligible b (allowance J I))).eventually_lt
      (tendsto_const_nhds (x:=(1:ℝ))) (by simpa using y.cost_lt)
  filter_upwards [m,g,v,b.eventually (eventually_gt_atTop 0)] with i t g v p
  exact individual_tests u _ _ (retain I) hp (heights _ _ p g)
    (pay _ _ rfl p v) (all_tests u _ _ t) L

theorem compact_family (hp : Function.Injective u) (e : ∀ i, agrees u f (q i))
    {Q : Set (Input J I)} (c : IsCompact Q)
    (h : ∀ x ∈ Q, DegreeCase x ∧ Neighborhood u f (transform x)) :
    ∃ M : ℝ, ∀ i, unit (totalWeight (n i) (q i)) ∈ Q →
      M ≤ radius (totalWeight (n i) (q i)) → Simultaneous L (totalWeight (n i) (q i)) := by
  refine compact_threshold c ?_
  intro x hx l a b
  exact degree_case L hp e a b (h x hx).1 (h x hx).2

end
end EPI.Quartet.Asymptotic
