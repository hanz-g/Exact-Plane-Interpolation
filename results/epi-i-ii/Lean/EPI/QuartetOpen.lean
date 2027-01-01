import EPI.QuartetChart

/-! Odd-center gluing on an actual principal open of the labelled point
space. The geometric polar expansion remains an explicit hypothesis. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision LinearMap Filter
namespace Cluster
variable {A X V I J : Type*} [CommRing A] [Algebra K A] [CharZero K]
  [AddCommGroup V] [Module K V]
  (T₀ : Frame K A) (ev : X → A →ₐ[K] K) (D : V →ₗ[K] A)
  (u : J ⊕ I → X) (n : J → ℕ) (q : I → Cluster K)
  (r : ∀ i, Motion (q i)) (s : I → Scale K)

variable [Fintype J] [Fintype I] [FiniteDimensional K V] [Nonempty X]

omit [CharZero K] in
theorem total_length :
    jetLength (totalWeight n q) = jetLength n + ∑ i, jetLength (q i).v.w := by
  simp [jetLength,Labels,Fintype.sum_sum_type,Fintype.sum_prod_type,totalWeight]

theorem open_bound (sep : ∀ a, (∀ x, ev x a = 0) → a = 0)
    (e : Function.Injective (ev ∘ u))
    (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L] :
    principalOn (chartEval ev)
      (fun x : Labels J I → X => Function.Injective x ∧
        finrank K (ker (chartJets T₀ ev D (totalWeight n q) x)) ≤
          finrank L (ker (genericMap L
            (raw (singles T₀ ev D u n) q (outer T₀ ev D u) r s)))) := by
  obtain ⟨b,hb,h⟩ := labelled_open ev (arcs T₀ ev u q r s) L sep
    (arcs_injective T₀ ev u q r s e) _ _ (grouped_regular T₀ ev D u n q r s)
  refine ⟨b,hb,fun x hx => ⟨(h x hx).1,?_⟩⟩
  rw [← grouped_kernel,← unshifted_kernel]
  exact (h x hx).2

variable [DecidableEq I]

theorem chart_odd_test (sep : ∀ a, (∀ x, ev x a = 0) → a = 0)
    (e : Function.Injective (ev ∘ u))
    (h : OddTest (singles T₀ ev D u n) q (outer T₀ ev D u))
    (g : ∀ i, ∀ᶠ t in cofinite, PolarAt (singles T₀ ev D u n) q (outer T₀ ev D u) i t) :
    principalOn (chartEval ev)
      (fun x : Labels J I → X => Function.Injective x ∧
        finrank K (ker (chartJets T₀ ev D (totalWeight n q) x)) =
          finrank K V - jetLength (totalWeight n q)) := by
  obtain ⟨r,s,hs⟩ := odd_test _ _ _ h g
  let L := FractionRing (PowerSeries K)
  obtain ⟨b,hb,hx⟩ := open_bound T₀ ev D u n q r s sep e L
  refine ⟨b,hb,fun x hxb => ⟨(hx x hxb).1,?_⟩⟩
  have hi := (hx x hxb).2
  rw [hs L,target_dimension,← total_length] at hi
  have lo := min_kernel (chartJets T₀ ev D (totalWeight n q) x) (le_refl _)
  rw [target_dimension] at lo
  omega

end Cluster

end
end EPI.Quartet
