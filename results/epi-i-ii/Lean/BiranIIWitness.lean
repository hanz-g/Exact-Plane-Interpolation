import BiranIIPlane
import BiranIIOpen

/-! The finite plane statement with a certified nonempty open set. -/
namespace BiranII
open Filter Module LinearMap
noncomputable section
variable {K V ι : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι]
  {k d : ℕ}

theorem plane_gluing (F : V →ₗ[K] Lower K d) (n : ι → ℕ) (p : ι → K × K)
    (hp : Function.Injective p)
    {χ : ℤ} (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (hi : Function.Injective (atSites n p k)) (hb : Function.Surjective (atSites n p (k+1)))
    (ho : (finrank K (ker ((truncatedJet 0 k d).comp F)) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (ker ((truncatedJet 0 (k+1) d).comp F)) : ℤ) = max (χ - tri (k+1)) 0) :
    ∃ P : MvPolynomial (ι × Bool) K,
      (∃ q, Function.Injective q ∧ MvPolynomial.eval (components q) P = 1) ∧
      ∀ q, MvPolynomial.eval (components q) P ≠ 0 →
      (finrank K (ker ((atSites n q d).comp F)) : ℤ) = max (χ - (jetLength n : ℤ)) 0 := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨G,hG⟩ := plane_collision F n p hχ hc hi hb ho ho'
  obtain ⟨u,hu,eq⟩ := hG.exists
  let p₀ := zoom u G ∘ p
  let E := fun q => (atSites n q d).comp F
  obtain ⟨P,hP,h⟩ := principal_kernel E (fun x => regular_site n (F x)) p₀
  refine ⟨P,⟨p₀,(zoom_bijective hu G).1.comp hp,hP⟩,?_⟩
  intro q hq
  have bound := h q hq
  have lower := min_kernel (E q) hχ
  rw [target_dimension] at lower
  change (finrank K (ker (E p₀)) : ℤ) = _ at eq
  change (finrank K (ker (E q)) : ℤ) = _
  omega

end
end BiranII
