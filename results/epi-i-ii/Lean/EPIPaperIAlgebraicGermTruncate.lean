import EPIPaperIAlgebraicGermSeries

/-! The local-to-formal map induces all finite quotients, with the same parameter and the same residue field. -/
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

structure Expansion (σ : A →+* PowerSeries K) (t : A) : Prop where
  reflects : ∀ a, IsUnit (σ a) → IsUnit a
  uniformizer : maximalIdeal A = Ideal.span {t}
  image : σ t = X
  coefficients : ∀ c : K, ∃ a, σ a = C c

theorem Expansion.reflects_order (h : Expansion σ t) (n : ℕ) (a : A) :
    X ^ n ∣ σ a ↔ t ^ n ∣ a := by
  constructor
  · induction n generalizing a with
    | zero => simp
    | succ n ih =>
      intro r
      have m : a ∈ maximalIdeal A := fun b =>
        PowerSeries.irreducible_X.not_isUnit
          (isUnit_of_dvd_unit (dvd_trans (dvd_pow_self _ (Nat.succ_pos n).ne') r) (b.map σ))
      rw [h.uniformizer,Ideal.mem_span_singleton] at m
      obtain ⟨b,rfl⟩ := m
      rw [pow_succ',map_mul,h.image] at r
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih b ((mul_dvd_mul_iff_left PowerSeries.X_ne_zero).mp r))
  intro r
  simpa only [map_pow,h.image] using map_dvd σ r

theorem Expansion.approx (h : Expansion σ t) (n : ℕ) (w : PowerSeries K) :
    ∃ a : A, X ^ n ∣ w - σ a := by
  induction n generalizing w with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨a,r⟩ := h.coefficients (constantCoeff w)
    obtain ⟨v,m⟩ := X_dvd_iff.mpr
      (show constantCoeff (w - σ a) = 0 by rw [map_sub,r,constantCoeff_C,sub_self])
    obtain ⟨b,p⟩ := ih v
    refine ⟨a+t*b,?_⟩
    rw [map_add,map_mul,h.image,← sub_sub,m,← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ p

end
end EPI.Incidence.Coble.AlgebraicGerm
