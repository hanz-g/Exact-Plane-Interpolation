import EPIPaperIMarkedSmoothCriterion

/-! Testing the full ideal on every infinitesimal or local quotient. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

open Matrix
variable [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {A : Matrix κ ι P} {ρ : P →+* K}

abbrev point {ρ : P →+* K} {J : Ideal P} (h : J ≤ RingHom.ker ρ) :=
  Ideal.Quotient.lift J ρ h

variable {J : Ideal P}

theorem residue_surj (s : Function.Surjective ρ) (h : J ≤ RingHom.ker ρ) :
    Function.Surjective (point h) := by
  intro y
  obtain ⟨x,rfl⟩ := s y
  exact ⟨Ideal.Quotient.mk J x,rfl⟩

theorem residue_unit (u : ∀ x, ρ x ≠ 0 → IsUnit x) (h : J ≤ RingHom.ker ρ)
    (x : P ⧸ J) (e : point h x ≠ 0) : IsUnit x := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (u _ e).map (Ideal.Quotient.mk J)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem twice (A : Matrix κ ι P) (h : J ≤ RingHom.ker ρ) :
    (A.map (Ideal.Quotient.mk J)).map (point h) = A.map ρ := rfl

theorem minor_quotient {i : ι} (s : Function.Surjective ρ) (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (p : Pivot (A.map ρ) i) (h : J ≤ RingHom.ker ρ) :
    maximal A ≤ J ↔ PrimitiveVector (point h) (A.map (Ideal.Quotient.mk J)) := by
  have t : Pivot ((A.map (Ideal.Quotient.mk J)).map (point h)) i := p
  rw [← minor_test (residue_surj s h) (residue_unit u h) t,← maximal_map,
    Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker]

end
end EPI.Incidence.Coble.MarkedSmooth
