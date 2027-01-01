import EPIPaperIAlgebraicGermTruncate

/-! The local ring and the disk agree at every infinitesimal order via the same map. -/
namespace EPI.Incidence.Coble.AlgebraicGerm
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Implicit
open EPI.Incidence.Coble.MarkedSmooth
open IsLocalRing
universe u
variable {K : Type u} [Field K] {ι κ : Type}
variable {F : κ → Expression ι} {x : ι → K}

open MarkedSlice
attribute [local instance] RingHom.ker_isPrime
variable {A : Type u} [CommRing A]

open PowerSeries
variable {y : ι → PowerSeries K}

variable [IsLocalRing A] {σ : A →+* PowerSeries K} {t : A}

theorem Expansion.truncated (h : Expansion σ t) (n : ℕ) :
    ∃ E : (A ⧸ maximalIdeal A ^ n) ≃+* (PowerSeries K ⧸ Ideal.span {X ^ n}),
      ∀ a : A, E (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (σ a) := by
  let I := maximalIdeal A ^ n
  let J : Ideal (PowerSeries K) := Ideal.span {X ^ n}
  have r (a : A) : σ a ∈ J ↔ a ∈ I := by
    rw [show I = Ideal.span {t ^ n} by unfold I; rw [h.uniformizer,Ideal.span_singleton_pow]]
    exact Ideal.mem_span_singleton.trans ((h.reflects_order n a).trans Ideal.mem_span_singleton.symm)
  let f := Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp σ)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ((r a).mpr ha))
  have p : Function.Injective f := by
    intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (σ a) = Ideal.Quotient.mk J (σ b) → _
    rw [Ideal.Quotient.eq,← map_sub,r,Ideal.Quotient.eq]
    exact id
  have q : Function.Surjective f := by
    intro w
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨a,u⟩ := h.approx n z
    exact ⟨Ideal.Quotient.mk I a,(Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr u)).symm⟩
  exact ⟨RingEquiv.ofBijective f ⟨p,q⟩,fun _ => rfl⟩

end
end EPI.Incidence.Coble.AlgebraicGerm
