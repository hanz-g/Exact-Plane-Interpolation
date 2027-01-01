import EPIPaperICommonSymmetricDirectionTwoCoefficients

/-! A single mixed monomial detects a jump of any size in a monotone flag -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}

open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
variable {V : ModuleCat.{u} A}


theorem mixed_jump {l : ℕ} (b c : Module.Basis Bool A V) (s : Monotone u₀) {a : A}
    (h : (write c (k+(l+1))).symm (mixedWord b c a k (l+1)) ∈ flag J u₀ (k+(l+1))) :
    ((l+1:ℕ):A) * (a * c.repr (b false) true) ∈ J ^ u₀ (k+1) := by
  have z (i : ℕ) (hi : i ≤ l+1) (g : 1 ≤ i) :
      a * (c.repr (b false) true ^ i * c.repr (b false) false ^ (l+1-i) *
        ((l+1).choose i : A)) ∈ J ^ u₀ (k+1) := by
    rw [← mixed_target b c a k (l+1) i hi]
    exact Ideal.pow_le_pow_right (s (show k+1 ≤ i+k by omega)) (h ⟨i+k,by omega⟩)
  apply from_two_coeffs (first_coprime b c)
  · simpa only [pow_one,Nat.add_sub_cancel,Nat.choose_one_right] using z 1 (by omega) le_rfl
  · simpa only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one] using
      z (l+1) le_rfl (by omega)

def carries (b c : Module.Basis Bool A V) (J : Ideal A) (u₀ : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ v ∈ flag J u₀ m, (write c m).symm (write b m v) ∈ flag J u₀ m

theorem carries.jump {b c : Module.Basis Bool A V} (h : carries b c J u₀ m)
    (s : Monotone u₀) {l : ℕ} (w : k+(l+1) = m) {a : A} (r : a ∈ J ^ u₀ k) :
    ((l+1:ℕ):A) * (a * c.repr (b false) true) ∈ J ^ u₀ (k+1) := by
  subst m
  have t := h _ (mixed_allowed b c k (l+1) s r)
  rw [LinearEquiv.apply_symm_apply] at t
  exact mixed_jump b c s t

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
