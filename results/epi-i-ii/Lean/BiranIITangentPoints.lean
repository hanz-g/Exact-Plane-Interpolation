import BiranIIFormalFinite

/-! The inner rows in the formal theorem are the Hasse-jet matrices
    at actual tangent points, not free symbols. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V ι : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι] (L : Type*) [Field L] [Algebra (PowerSeries K) L]
  [IsFractionRing (PowerSeries K) L] {k : ℕ} {χ : ℤ}

theorem formal_sites (F : ∀ j, V →ₗ[K] Layer K j) (n : ι → ℕ) (p : ι → K × K)
    (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (hi : Function.Injective (atSites n p k)) (hb : Function.Surjective (atSites n p (k+1)))
    (ho : (finrank K (orderFlag F k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (orderFlag F (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    ∃ a b t : K, ∃ ht : t ≠ 0,
      (finrank L (ker (genericMap L (tangentFamily F (layerAt n p) a b t ht))) : ℤ) =
        max (χ - jetLength n) 0 := by
  rw [← target_dimension K n] at hc ho' ⊢
  refine formal_adjacent F (layerAt n p) L hχ hc ?_ ?_ ho ho'
  · have e := previous_size n p k
    rwa [(space_empty n p k).mpr hi, Nat.add_zero] at e
  · rw [previous_sites]
    exact range_eq_top.mpr hb

end
end BiranII
