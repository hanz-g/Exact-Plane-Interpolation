import BiranIIChartJet
import BiranIIFinitePlane

/-! The single-centre gluing rule on a two-coordinate differential chart,
    using only the prescribed adjacent equalities at one centre. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A V U ι : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Fintype ι] [FiniteDimensional K V]
  (T : Frame K A) (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (u : U) (n : ι → ℕ) {k : ℕ} {χ : ℤ}

theorem chart_adjacent (h : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (hi : genericExact K n k) (hb : genericExact K n (k+1))
    (ho : (finrank K (orderFlag (chartSymbol T ev C u) k) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (orderFlag (chartSymbol T ev C u) (k+1)) : ℤ) = max (χ - tri (k+1)) 0) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      (finrank K (ker (chartJets T ev C n x)) : ℤ) = max (χ - jetLength n) 0) := by
  obtain ⟨q,hq,hi',hb'⟩ := joint_witness hi hb
  have he := (space_empty n q k).mp (hi'.trans (Nat.sub_eq_zero_of_le hc.1))
  have hs := space_onto n q _ hc.2.le hb'
  obtain ⟨G,hG⟩ := moving_adjacent (FractionRing (PowerSeries K))
    (chartSymbol T ev C u) n q hχ hc he hs ho ho'
  obtain ⟨P,hP,hx⟩ := chart_bound T ev C u n (G ∘ q) h (G.injective.comp hq)
  refine ⟨P,hP,fun x hx' => ⟨(hx x hx').1,?_⟩⟩
  have l := min_kernel (chartJets T ev C n x) hχ
  rw [target_dimension] at l
  exact le_antisymm ((Int.ofNat_le.mpr (hx x hx').2).trans hG.le) l

theorem chart_collision (h : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (q : ι → K × K) (hq : Function.Injective q) (s : ℕ) :
    principalOn (chartEval ev) (fun x : ι → U => Function.Injective x ∧
      finrank K (ker (chartJets T ev C n x)) ≤
        finrank K (orderFlag (chartSymbol T ev C u) s) +
        ∑ j ∈ Finset.range s,
          (outerSize (chartSymbol T ev C u) j - innerSize (layerAt n q) j)) := by
  obtain ⟨G,hG⟩ := moving_collision (FractionRing (PowerSeries K))
    (chartSymbol T ev C u) n q s
  obtain ⟨P,hP,hx⟩ := chart_bound T ev C u n (G ∘ q) h (G.injective.comp hq)
  exact ⟨P,hP,fun x hx' => ⟨(hx x hx').1,(hx x hx').2.trans hG⟩⟩
end
end BiranII
