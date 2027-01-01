import EPIPaperIMarkedSmoothQuotient
import EPIPaperIMarkedSmoothStalk

/-! Smoothness of the original finite-type quotient, rather than only a model in auxiliary variables. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

variable {J : Ideal P} (r : (P ⧸ J) →+* K) (ρ : P →+* K) [Algebra K P]

theorem smooth_at (h : ∀ a, r (Ideal.Quotient.mk J a) = ρ a)
    (s : Algebra.FormallySmooth K (Local ρ ⧸ extend ρ J)) :
    Algebra.IsSmoothAt K (RingHom.ker r) := by
  have := localization r ρ h
  have : IsScalarTower K (P ⧸ J) (Local ρ ⧸ extend ρ J) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e := IsLocalization.algEquiv (RingHom.ker r).primeCompl
    (Local ρ ⧸ extend ρ J) (Local r)
  exact Algebra.FormallySmooth.of_equiv (e.restrictScalars K)

end
end EPI.Incidence.Coble.MarkedSmooth
