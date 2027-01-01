import BiranIIFullRows

/-! Adjacent gluing using the full formal filtration, without a bound
    on Taylor degrees or an assumption about eventual stabilization. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  (F : ∀ j, V →ₗ[K] Layer K j) (J : ∀ j, Layer K j →ₗ[K] Z)
  [FiniteDimensional K V] [FiniteDimensional K Z]
  {k : ℕ} {χ : ℤ}

theorem formal_last (hc : critical (finrank K Z) k)
    (hi : finrank K (previous J k) = tri k)
    (hb : previous J (k+1) = ⊤)
    (ho : (finrank K (orderFlag F k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < finrank K Z →
      (finrank K (orderFlag F (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    ((finrank K (orderFlag F (k+1)) +
      ∑ j ∈ Finset.range (k+1), (outerSize F j - innerSize J j) : ℕ) : ℤ) =
      max (χ - finrank K Z) 0 := by
  rw [Finset.sum_range_succ,initial_loss_zero F J hi]
  have r := symbol_step J k
  rw [hi,hb,finrank_top] at r
  have e := initial_step F k
  rcases hc with ⟨l,u⟩
  by_cases h : tri k < finrank K Z
  · specialize ho' h
    omega
  · omega

variable (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
  [CharZero K]

theorem formal_adjacent (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (finrank K Z) k)
    (hi : finrank K (previous J k) = tri k)
    (hb : previous J (k+1) = ⊤)
    (ho : (finrank K (orderFlag F k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < finrank K Z →
      (finrank K (orderFlag F (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    ∃ a b t : K, ∃ ht : t ≠ 0,
      (finrank L (ker (genericMap L (tangentFamily F J a b t ht))) : ℤ) =
        max (χ - finrank K Z) 0 := by
  obtain ⟨a,b,t,ht,r⟩ := formal_collision F J L (k+1)
  refine ⟨a,b,t,ht,le_antisymm ?_ (fraction_lower L _ hχ)⟩
  rw [← formal_last F J hc hi hb ho ho']
  exact Int.ofNat_le.mpr r

end
end BiranII
