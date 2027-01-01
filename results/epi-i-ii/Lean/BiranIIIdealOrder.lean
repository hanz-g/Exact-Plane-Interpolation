import BiranIIRawPartial
import BiranIIEuler

/-! The vanishing-order test using only the first-order cotangent identity.
    Characteristic zero enters in the Euler descent through degree n. -/
namespace BiranII
open Module
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  (T : Frame K A) (p : A →ₐ[K] K)

theorem derivatives_ideal (he : cotangentIdentity T p) (a : A) (n : ℕ)
    (h : lowDerivatives T p n a) : a ∈ atPoint p ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      rw [pow_one,mem_atPoint]
      simpa using h 0 0 (by decide)
    obtain ⟨hx,hy⟩ := low_derivatives_step T p h
    have h0 := ih a (fun i j e => h i j (by omega))
    have g := euler_mod T p he n h0
    have e : eulerField T p a ∈ atPoint p ^ (n+1) := by
      simp only [eulerField,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      rw [pow_succ']
      exact add_mem (Ideal.mul_mem_mul (center_mem p _) (ih _ hx))
        (Ideal.mul_mem_mul (center_mem p _) (ih _ hy))
    have ht := add_mem g e
    rw [sub_add_cancel] at ht
    have hf := Ideal.mul_mem_left _ (algebraMap K A (n:K)⁻¹) ht
    have hel : algebraMap K A (n:K)⁻¹ * (n:A) = 1 := by
      rw [← map_natCast (algebraMap K A),← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),
        map_one]
    rwa [← mul_assoc,hel,one_mul] at hf

theorem chart_ideal_iff (he : cotangentIdentity T p) (a : A) (n : ℕ) :
    a ∈ atPoint p ^ n ↔ ∀ j, j < n → chartTaylor T p j a = 0 :=
  ⟨fun h => ideal_taylor T p h,fun h => derivatives_ideal T p he a n ((raw_iff T p a n).mpr h)⟩

end
end BiranII
