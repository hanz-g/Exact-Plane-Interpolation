import EPIPaperIMarkedSmoothQuotient

/-! After killing any subfamily, each remaining equation still has a nonzero first-order direction. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

variable {g : ι → P} {ρ : P →+* K}
abbrev part (g : ι → P) (s : Finset ι) := Ideal.span (g '' (s : Set ι))

theorem Onto.survive (h : Onto ρ g) (r : Function.Surjective ρ)
    {s : Finset ι} {i : ι} (u : i ∉ s) :
    ∃ (v : (P ⧸ part g s) →+* K) (w : (P ⧸ part g s) →+* D K),
      Function.Surjective v ∧ (∀ x, (w x).fst = v x) ∧
      w (Ideal.Quotient.mk (part g s) (g i)) = eps 1 := by
  classical
  obtain ⟨l,p⟩ := h (Pi.single i 1)
  have a : part g s ≤ RingHom.ker ρ :=
    le_trans (Ideal.span_mono (Set.image_subset_range _ _)) h.origin
  have b : part g s ≤ RingHom.ker l := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have t : j ≠ i := by rintro rfl; exact u hj
    rw [SetLike.mem_coe,RingHom.mem_ker,p.2,Pi.single_eq_of_ne t]
    rfl
  refine ⟨Ideal.Quotient.lift _ ρ a,Ideal.Quotient.lift _ l b,?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := r x
    exact ⟨Ideal.Quotient.mk _ y,rfl⟩
  · intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact p.1 y
  · change l (g i) = _
    rw [p.2,Pi.single_eq_same]

end
end EPI.Incidence.Coble.MarkedSmooth
