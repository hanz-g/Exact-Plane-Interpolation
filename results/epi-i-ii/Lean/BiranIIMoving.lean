import BiranIIIdentify

/-! One formal collision suffices: the tangent transformation is actual
    and the conclusion is on the entire moving Hasse matrix. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V ι : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι] (L : Type*) [Field L] [Algebra (PowerSeries K) L]
  [IsFractionRing (PowerSeries K) L] {k : ℕ} {χ : ℤ}
  (F : ∀ j, V →ₗ[K] Layer K j) (n : ι → ℕ) (p : ι → K × K)

theorem moving_collision (q : ℕ) :
    ∃ G : (K × K) ≃ₗ[K] (K × K),
      finrank L (ker (genericMap L (movingJet F n (G ∘ p)))) ≤
        finrank K (orderFlag F q) +
          ∑ j ∈ Finset.range q, (outerSize F j - innerSize (layerAt n p) j) := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨a,b,t,ht,h⟩ := formal_collision F (layerAt n p) L q
  exact ⟨(pointMotion a b t ht).symm, by rwa [← moving_kernel L F n p a b t ht]⟩

theorem moving_adjacent (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (hi : Function.Injective (atSites n p k)) (hb : Function.Surjective (atSites n p (k+1)))
    (ho : (finrank K (orderFlag F k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (orderFlag F (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    ∃ G : (K × K) ≃ₗ[K] (K × K),
      (finrank L (ker (genericMap L (movingJet F n (G ∘ p)))) : ℤ) =
        max (χ - jetLength n) 0 := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨a,b,t,ht,h⟩ := formal_sites L F n p hχ hc hi hb ho ho'
  exact ⟨(pointMotion a b t ht).symm, by rwa [← moving_kernel L F n p a b t ht]⟩

end
end BiranII
