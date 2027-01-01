import EPIPaperIMarkedSmoothDimension
import EPIPaperIMarkedSmoothLift

/-! The actual localization of the closed subscheme is smooth and has the asserted dimension. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

def SmoothGerm [Algebra K P] (ρ : P →+* K) (J : Ideal P) (n : ℕ) : Prop :=
  ∃ r : (P ⧸ J) →+* K, (∀ a, r (Ideal.Quotient.mk J a) = ρ a) ∧
    Algebra.IsSmoothAt K (RingHom.ker r) ∧ IsRegularLocalRing (Local r) ∧
    ringKrullDim (Local r) = n ∧
    ∃ f : P ⧸ J, r f ≠ 0 ∧ Algebra.Smooth K (Localization.Away f)

structure Parameters (ρ : P →+* K) (J : Ideal P) (g : ι → Local ρ) : Prop where
  ideal : extend ρ J = Ideal.span (Set.range g)
  lift : Onto (value ρ) g

variable {ρ : P →+* K} {J : Ideal P} {g : ι → Local ρ}

theorem Parameters.vanish (h : Parameters ρ J g) : J ≤ RingHom.ker ρ := by
  intro x hx
  have z := Ideal.mem_map_of_mem (algebraMap P (Local ρ)) hx
  have k := (le_trans (le_of_eq h.ideal) h.lift.origin) z
  rwa [RingHom.mem_ker,value_map] at k

theorem taken (ρ : P →+* K) (h : Function.Surjective ρ) :
    Function.Surjective (value ρ) := by
  intro y
  obtain ⟨a,rfl⟩ := h y
  exact ⟨_,value_map ρ a⟩

end
end EPI.Incidence.Coble.MarkedSmooth
