import BiranIISplit

/-! Finite gluing on the actual affine jets of a plane linear series.
  The degree d of the chart means strict inequality, i.e., total degree < d.
  Every cofinite choice below is along an explicitly constructed line. -/
namespace BiranII
open Filter Module LinearMap
noncomputable section
variable {K V ι : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι]
  {k d : ℕ}

theorem plane_collision (F : V →ₗ[K] Lower K d) (n : ι → ℕ) (p : ι → K × K)
    {χ : ℤ} (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (hi : Function.Injective (atSites n p k)) (hb : Function.Surjective (atSites n p (k+1)))
    (ho : (finrank K (ker ((truncatedJet 0 k d).comp F)) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (ker ((truncatedJet 0 (k+1) d).comp F)) : ℤ) = max (χ - tri (k+1)) 0) :
    ∃ G : (K × K) ≃ₗ[K] (K × K), ∀ᶠ u : K in cofinite, u ≠ 0 ∧
      (finrank K (ker ((atSites n (zoom u G ∘ p) d).comp F)) : ℤ) =
        max (χ - (jetLength n : ℤ)) 0 := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  rw [jet_origin] at ho ho'
  rw [← target_dimension K n] at hc ho'
  rw [← outer_next] at ho'
  obtain ⟨a,b,t,ht,c⟩ := adjacent_filtered ((lowPart K d k).comp F) ((layerOf K d k).comp F)
    (atSites n p k) (layerAt n p k) hχ hc hi (bubble_onto n p hb) ho ho'
  have h := c (moveLower k a b t ht) (fun s => (tailSeries d k n p a b t ht s).comp F)
    (fun x => tail_zero (F x) _ _ _ _ _ _ _) (fun x => tail_path (F x) _ _ _ _ _ _ _)
  refine ⟨(pointMotion a b t ht).symm, ((eventually_cofinite_ne 0).and h).mono ?_⟩
  rintro u ⟨hu,he⟩
  rw [raw_at_sites F k n p a b t ht hu, target_dimension K n] at he
  exact ⟨hu,he⟩

end
end BiranII
