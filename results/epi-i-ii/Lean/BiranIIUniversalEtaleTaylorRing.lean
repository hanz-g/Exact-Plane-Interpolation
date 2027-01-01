import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The true order-n infinitesimal coordinate ring over an arbitrary
coefficient ring. This is the relative diagonal thickening used to
compute universal étale Taylor coefficients on the same surface chart. -/
namespace BiranII.UniversalEtaleTaylorRing
open MvPolynomial
set_option autoImplicit false
noncomputable section
universe u
variable (A : Type u) [CommRing A]
abbrev EpsIdeal := idealOfVars (Fin 2) A
abbrev Truncated (n : ℕ) := MvPolynomial (Fin 2) A ⧸ (EpsIdeal A)^n

theorem ker_constantCoeff :
    RingHom.ker (constantCoeff : MvPolynomial (Fin 2) A →+* A) = EpsIdeal A := by
  ext p
  change p.coeff 0 = 0 ↔ p ∈ EpsIdeal A
  rw [← pow_one (EpsIdeal A), mem_pow_idealOfVars_iff']
  constructor
  · intro hp m hm
    have hm0 : m.degree = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm)
    simpa only [(Finsupp.degree_eq_zero_iff m).mp hm0] using hp
  · intro hp
    exact hp 0 (by simp)

theorem truncation_le_ker (n : ℕ) (hn : n ≠ 0) :
    (EpsIdeal A)^n ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin 2) A →+* A) := by
  rw [ker_constantCoeff A]
  exact Ideal.pow_le_self hn

def augmentation (n : ℕ) (hn : n ≠ 0) : Truncated A n →+* A :=
  Ideal.Quotient.lift _ constantCoeff (truncation_le_ker A n hn)

theorem augmentation_mk (n : ℕ) (hn : n ≠ 0) (p : MvPolynomial (Fin 2) A) :
    augmentation A n hn (Ideal.Quotient.mk _ p) = p.coeff 0 := rfl

theorem augmentation_surjective (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective (augmentation A n hn) := by
  intro a
  exact ⟨Ideal.Quotient.mk _ (C a), by
    rw [augmentation_mk]
    simp⟩

theorem augmentation_ker_pow (n : ℕ) (hn : n ≠ 0) :
    (RingHom.ker (augmentation A n hn))^n = ⊥ := by
  unfold augmentation
  rw [Ideal.ker_quotient_lift,ker_constantCoeff A,← Ideal.map_pow,Ideal.map_quotient_self]

def truncatedCoeff (n : ℕ) (m : Fin 2 →₀ ℕ) (hm : m.degree < n) :
    Truncated A n →ₗ[A] A :=
  (((EpsIdeal A)^n).restrictScalars A).liftQ (MvPolynomial.lcoeff A m) (by
    intro p hp
    change p.coeff m = 0
    exact (mem_pow_idealOfVars_iff' n p).mp hp m hm)

theorem truncatedCoeff_mk (n : ℕ) (m : Fin 2 →₀ ℕ) (hm : m.degree < n)
    (p : MvPolynomial (Fin 2) A) :
    truncatedCoeff A n m hm (Ideal.Quotient.mk _ p) = p.coeff m := rfl
end
end BiranII.UniversalEtaleTaylorRing
