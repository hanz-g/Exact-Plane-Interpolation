import EPIPaperIMarkedSmoothLocus

/-! Jacobian criterion in ambient affine space with its original determinantal ideal. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

variable [Fintype κ] {ρ : MvPolynomial κ K →+* K} {J : Ideal (MvPolynomial κ K)}
variable {g : ι → Local ρ}

theorem ambient_dim (h : Function.Surjective ρ) :
    ringKrullDim (Local ρ) = Fintype.card κ := by
  have := RingHom.ker_isMaximal_of_surjective _ h
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (RingHom.ker ρ),
    MvPolynomial.height_eq_natCard_of_isMaximal,Nat.card_eq_fintype_card]
  simp

theorem Parameters.regular [Fintype ι] (h : Parameters ρ J g) (s : Function.Surjective ρ)
    {n : ℕ} (e : n + Fintype.card ι = Fintype.card κ) :
    IsRegularLocalRing (Local ρ ⧸ extend ρ J) ∧
    ringKrullDim (Local ρ ⧸ extend ρ J) = n := by
  obtain ⟨m,d⟩ := h.lift.dimension (taken ρ s) h.ideal
  rw [ambient_dim s,← e,Nat.cast_add] at d
  refine ⟨m,?_⟩
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at d ⊢
  norm_cast at d ⊢
  exact Nat.add_right_cancel d

theorem Parameters.open_smooth [Fintype ι] [PerfectField K]
    (h : Parameters ρ J g) (s : Function.Surjective ρ) {n : ℕ}
    (e : n + Fintype.card ι = Fintype.card κ) : SmoothGerm ρ J n := by
  let r : (MvPolynomial κ K ⧸ J) →+* K := Ideal.Quotient.lift J ρ h.vanish
  have t : ∀ x, r (Ideal.Quotient.mk J x) = ρ x := fun _ => rfl
  have m := smooth_at r ρ t (h.lift.quotient (taken ρ s) h.ideal)
  have := localization r ρ t
  let E := IsLocalization.algEquiv (RingHom.ker r).primeCompl
    (Local ρ ⧸ extend ρ J) (Local r)
  obtain ⟨l,b⟩ := h.regular s e
  have : Algebra.FinitePresentation K (MvPolynomial κ K ⧸ J) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,u,a⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K (RingHom.ker r)
  exact ⟨r,t,m,E.toRingEquiv.isRegularLocalRing_iff.mp l,
    (ringKrullDim_eq_of_ringEquiv E.toRingEquiv).symm.trans b,f,u,a⟩

end
end EPI.Incidence.Coble.MarkedSmooth
