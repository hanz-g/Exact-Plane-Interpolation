import EPIPaperIMarkedSmoothKernelCriterion

/-! A corank-one determinantal ideal is forced by the degree-zero modules. No choice of a functorial isomorphism is needed. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
universe u w
variable {K P : Type u} {Q : Type w} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

open Matrix
variable [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {A : Matrix κ ι P} {ρ : P →+* K}

variable {I : Ideal P}

theorem detected (s : Function.Surjective ρ) (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (c : I ≤ RingHom.ker ρ)
    (e : ∀ {S : Type u} [CommRing S] (σ : P →+* S),
      Nonempty (LinearMap.ker (A.map σ).mulVecLin ≃ₗ[S] ↥(I.map σ).annihilator)) :
    maximal A = I := by
  obtain ⟨E⟩ := e ρ
  obtain ⟨f⟩ := free_iff.mpr (show I.map ρ = ⊥ by rw [Ideal.map_eq_bot_iff_le_ker];exact c)
  obtain ⟨i,p⟩ := pivot_of_line (f.trans E.symm)
  have test (J : Ideal P) : maximal A ≤ J ↔ I ≤ J := by
    let σ := Ideal.Quotient.mk J
    obtain ⟨G⟩ := e σ
    have b := zero_matrix_test σ s u p
    have d := @free_iff (P ⧸ J) _ (I.map σ)
    rw [Ideal.map_eq_bot_iff_le_ker] at d
    rw [show RingHom.ker σ = J by rw [show σ = Ideal.Quotient.mk J from rfl,Ideal.mk_ker]] at b d
    rw [← b,← d]
    exact ⟨fun ⟨x⟩ => ⟨x.trans G⟩,fun ⟨x⟩ => ⟨x.trans G.symm⟩⟩
  exact le_antisymm ((test I).mpr le_rfl) ((test _).mp le_rfl)

end
end EPI.Incidence.Coble.MarkedSmooth
