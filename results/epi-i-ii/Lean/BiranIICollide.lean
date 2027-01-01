import BiranIITotals
import BiranIISeparatedOuter
import BiranIIIdealGluing

/-! The all-degree collision bound and maximal rank on supported
    graded comparisons, for actual fat-point conditions. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A V U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [IsDomain A] [IsNoetherianRing A] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι] (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (T : Frame K A) (u : U) (n : ι → ℕ) (p : ι → K × K)

theorem simultaneous_exhaustion (h : Function.Injective C)
    (ht : cotangentSpan T (ev u)) (hp : Function.Injective p) :
    ∃ s, exhausted (chartSymbol T ev C u) (layerAt n p) s :=
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  exhaust_common _ _ (exhaust_outer ev C T u h (cotangent_euler _ _ ht))
    (exhaust_inner n p hp)

omit [IsDomain A] [IsNoetherianRing A] in
theorem collision_exhausted
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (hp : Function.Injective p) {s : ℕ}
    (hs : exhausted (chartSymbol T ev C u) (layerAt n p) s) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      finrank K (fatAtMany ev C n x) ≤ collisionCost (chartSymbol T ev C u) (layerAt n p) s) := by
  obtain ⟨P,hP,hx⟩ := chart_collision T ev C u n sep p hp s
  refine ⟨P,hP,fun x h => ⟨(hx x h).1,?_⟩⟩
  have g := (hx x h).2
  rw [hs.1,finrank_bot,zero_add,chart_ker_is_fat ev C T (fun z =>
    cotangent_euler _ _ (ht z))] at g
  exact g

theorem all_degree_collision (h : Function.Injective C)
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0) (ht : ∀ z, cotangentSpan T (ev z))
    (hp : Function.Injective p) :
    ∃ s, exhausted (chartSymbol T ev C u) (layerAt n p) s ∧
      principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
        finrank K (fatAtMany ev C n x) ≤
          collisionCost (chartSymbol T ev C u) (layerAt n p) s) := by
  obtain ⟨s,hs⟩ := simultaneous_exhaustion ev C T u n p h (ht u) hp
  exact ⟨s,hs,collision_exhausted ev C T u n p sep ht hp hs⟩

end
end BiranII
