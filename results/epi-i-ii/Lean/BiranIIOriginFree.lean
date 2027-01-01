import BiranIIWitness
import BiranIITranslate

/-! General affine centre. The output certificate is in the coordinates
    of the original affine plane, not in recentered coordinates. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
  {k d : ℕ}

def recenter (F : V →ₗ[K] Lower K d) (z : K × K) : V →ₗ[K] Lower K d :=
  (truncatedJet z d d).comp F

theorem recenter_zero (F : V →ₗ[K] Lower K d) (z : K × K) (j : ℕ) :
    ker ((truncatedJet 0 j d).comp (recenter F z)) =
      ker ((truncatedJet z j d).comp F) := by
  ext x
  rw [mem_ker,mem_ker]
  have h := translate_test z 0 (F x) j
  rw [add_zero] at h
  exact h

theorem recenter_sites (F : V →ₗ[K] Lower K d) (z : K × K)
    (n : ι → ℕ) (q : ι → K × K) :
    ker ((atSites n q d).comp (recenter F z)) =
      ker ((atSites n (fun i => z + q i) d).comp F) := by
  ext x
  rw [mem_ker,mem_ker,comp_apply,comp_apply,funext_iff,funext_iff]
  exact forall_congr' (fun i => translate_test z (q i) (F x) (n i))

omit [Infinite K] in
theorem arbitrary_center [CharZero K] [FiniteDimensional K V] [Fintype ι]
    (F : V →ₗ[K] Lower K d) (z : K × K) (n : ι → ℕ) (p : ι → K × K)
    (hp : Function.Injective p)
    {χ : ℤ} (hχ : χ ≤ (finrank K V : ℤ)) (hc : critical (jetLength n) k)
    (hi : Function.Injective (atSites n p k)) (hb : Function.Surjective (atSites n p (k+1)))
    (ho : (finrank K (ker ((truncatedJet z k d).comp F)) : ℤ) = max (χ - tri k) 0)
    (ho' : tri k < jetLength n →
      (finrank K (ker ((truncatedJet z (k+1) d).comp F)) : ℤ) = max (χ - tri (k+1)) 0) :
    ∃ P : MvPolynomial (ι × Bool) K,
      (∃ q, Function.Injective q ∧ MvPolynomial.eval (components q) P = 1) ∧
      ∀ q, MvPolynomial.eval (components q) P ≠ 0 →
      (finrank K (ker ((atSites n q d).comp F)) : ℤ) = max (χ - (jetLength n : ℤ)) 0 := by
  let _ : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  rw [← recenter_zero F z k] at ho
  rw [← recenter_zero F z (k+1)] at ho'
  obtain ⟨P,⟨q,hq,e⟩,hg⟩ := plane_gluing (recenter F z) n p hp hχ hc hi hb ho ho'
  have good := hg q (by rw [e]; exact one_ne_zero)
  rw [recenter_sites] at good
  let y := fun i => z + q i
  have hy : Function.Injective y := fun _ _ he => hq (add_left_cancel he)
  let E := fun w => (atSites n w d).comp F
  obtain ⟨R,hR,h⟩ := principal_kernel E (fun x => regular_site n (F x)) y
  refine ⟨R,⟨y,hy,hR⟩,?_⟩
  intro w hw
  have bound := h w hw
  have lower := min_kernel (E w) hχ
  rw [target_dimension] at lower
  change (finrank K (ker (E y)) : ℤ) = _ at good
  change (finrank K (ker (E w)) : ℤ) = _
  omega

end
end BiranII
