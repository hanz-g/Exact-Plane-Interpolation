import EPI.LiftCoefficient
import EPI.CollisionIntrinsic
import BiranIIExhaust

/-! Paper II, Lemma 5.4. A single cutoff, depending only on the marked
jets, works for every source series, splitting and admissible lift. -/
namespace EPI.Leading
open EPIOneMarkedRees EPI.PolynomialJet BiranII EPI.Collision Module LinearMap
noncomputable section
set_option autoImplicit false

variable {K ι V : Type*} [Field K]
  (w : ι → ℕ) (p : ι → K × K)
  [AddCommGroup V] [Module K V] (F : ∀ j, V →ₗ[K] Layer K j)

theorem coefficient_row {k : ℕ} (s : Split (layerAt w p))
    (hk : previous (layerAt w p) k = ⊤) {x : V} (hx : x ∈ ker (s.reduced F k 0))
    (i : Fin k) :
    (∃ f : R K, f ∈ system w p (i.val+1) ∧
      top (i.val+1) f = form K (i.val+1) (F (i.val+1) x)) ∧
    ∀ f : R K, f ∈ system w p (i.val+1) →
      top (i.val+1) f = form K (i.val+1) (F (i.val+1) x) →
      s.reduced F k 1 x i =
        - (symbolKernel (layerAt w p) i.val).mkQ (layerCoeff K i.val f) := by
  constructor
  · apply liftable
    by_cases h : i.val+1 < k
    · exact (s.special F k x).mp hx _ h
    · rw [symbolKernel,mem_ker,comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
        show i.val+1 = k from by omega,hk]
      exact Submodule.mem_top
  · intro f hf ht
    rw [s.derivative]
    exact negative_term w p s _ hf ht

/-- The rank estimate is for the original, unreduced generic kernel.
The second clause fixes all splittings and polynomial representatives. -/
theorem first_differential [Infinite K] [Fintype ι] (hp : Function.Injective p)
    (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [FiniteDimensional K V] :
    ∃ d : ℕ, ∀ k ≥ d, ∀ (F : ∀ j, V →ₗ[K] Layer K j) (s : Split (layerAt w p)),
      ker (genericMap L (collisionSeries F (layerAt w p))) =
        ker (genericMap L (s.reduced F k)) ∧
      finrank L (ker (genericMap L (collisionSeries F (layerAt w p)))) +
        firstRank (s.reduced F k) ≤ finrank K (ker (s.reduced F k 0)) ∧
      ∀ x ∈ ker (s.reduced F k 0), ∀ i : Fin k,
        (∃ f : R K, f ∈ system w p (i.val+1) ∧
          top (i.val+1) f = form K (i.val+1) (F (i.val+1) x)) ∧
        ∀ f : R K, f ∈ system w p (i.val+1) →
          top (i.val+1) f = form K (i.val+1) (F (i.val+1) x) →
          ∀ t : Split (layerAt w p), t.reduced F k 1 x i =
            - (symbolKernel (layerAt w p) i.val).mkQ (layerCoeff K i.val f) := by
  obtain ⟨d,hd⟩ := exhaust_inner w p hp
  refine ⟨d,fun k h F s => ?_⟩
  have hk : previous (layerAt w p) k = ⊤ :=
    eq_top_iff.mpr (hd ▸ previous_mono (layerAt w p) h)
  refine ⟨s.exact_kernel F L hk,s.obstruction F L k,fun x hx i => ?_⟩
  obtain ⟨e,u⟩ := coefficient_row w p F s hk hx i
  exact ⟨e,fun f hf ht t => by rw [← s.derivative_agree t F hk x hx]; exact u f hf ht⟩
end
end EPI.Leading
