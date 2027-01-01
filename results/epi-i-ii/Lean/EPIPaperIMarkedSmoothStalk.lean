import EPIPaperIMarkedSmoothDual

/-! The quotient of the ambient local ring is the local ring of the original closed locus. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

variable {J : Ideal P} (r : (P ⧸ J) →+* K) (ρ : P →+* K)

theorem complement (h : ∀ a, r (Ideal.Quotient.mk J a) = ρ a) :
    Algebra.algebraMapSubmonoid (P ⧸ J) (RingHom.ker ρ).primeCompl =
      (RingHom.ker r).primeCompl := by
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    change r (Ideal.Quotient.mk J a) ≠ 0
    rw [h]
    exact ha
  intro a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨y,show ρ y ≠ 0 by rw [← h]; exact a,rfl⟩

abbrev Local (ρ : P →+* K) := Localization.AtPrime (RingHom.ker ρ)
abbrev extend (ρ : P →+* K) (J : Ideal P) := J.map (algebraMap P (Local ρ))

theorem localization (h : ∀ a, r (Ideal.Quotient.mk J a) = ρ a) :
    IsLocalization (RingHom.ker r).primeCompl (Local ρ ⧸ extend ρ J) := by
  rw [← complement r ρ h]
  infer_instance

end
end EPI.Incidence.Coble.MarkedSmooth
