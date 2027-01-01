import EPIPaperIMarkedSmoothThickening

/-! The maximal-minor ideal is intrinsic to the nonzero lifting functor in corank one. -/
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

def Represents (ρ : P →+* K) (t : ∀ J : Ideal P, J ≤ RingHom.ker ρ → Prop)
    (A : Matrix κ ι P) :=
  (∃ i, Pivot (A.map ρ) i) ∧
  ∀ (J : Ideal P) (h : J ≤ RingHom.ker ρ),
    PrimitiveVector (point h) (A.map (Ideal.Quotient.mk J)) ↔ t J h

structure Defines (ρ : P →+* K) (t : ∀ J : Ideal P, J ≤ RingHom.ker ρ → Prop)
    (I : Ideal P) : Prop where
  closed : I ≤ RingHom.ker ρ
  test : ∀ (J : Ideal P) (h : J ≤ RingHom.ker ρ), I ≤ J ↔ t J h

variable {t : ∀ J : Ideal P, J ≤ RingHom.ker ρ → Prop} {I J : Ideal P}

theorem Defines.unique (a : Defines ρ t I) (b : Defines ρ t J) : I = J :=
  le_antisymm ((a.test _ b.closed).mpr ((b.test _ b.closed).mp le_rfl))
    ((b.test _ a.closed).mpr ((a.test _ a.closed).mp le_rfl))

theorem Represents.defines (s : Function.Surjective ρ) (u : ∀ x, ρ x ≠ 0 → IsUnit x)
    (a : Represents ρ t A) (r : t (RingHom.ker ρ) le_rfl) :
    Defines ρ t (maximal A) := by
  obtain ⟨⟨i,p⟩,b⟩ := a
  have e := fun J h => (minor_quotient s u p (J:=J) h).trans (b J h)
  exact ⟨(e _ le_rfl).mpr r,e⟩

end
end EPI.Incidence.Coble.MarkedSmooth
