import EPIPaperICommonPoleReciprocalCharts

/-! I, §7.1. Regularity on the tame cover implies the exact finite and infinite pole bounds, without any assumption on the remainder. -/

namespace EPI.FastChain.Pole
noncomputable section
set_option autoImplicit false
open Finset Polynomial
universe u
variable {K : Type u} [Field K] {r s : RatFunc K} {g : K[X]}

section
/-! I, §7.1. Deduce the two signed pole bounds directly from regularity upstairs on a cyclic chart, including arbitrary common ramification. -/
variable {A L : Type u} [CommRing A] [Field L] {φ : K[X] →+* A}
    {ι : A →+* L} {σ : RatFunc K →+* L}
variable [IsDomain A] {t : A} {m : ℕ} {l d : ℤ}

/-- Isolating the character costs less than one power of the coarse uniformizer.
The possible endpoint with integral character is included. -/
theorem separate_character (hι : Function.Injective ι) (ht : t ≠ 0) (u : ¬ IsUnit t)
    (lo : m*d ≤ l) (hi : l < m*(d+1)) (v : ι t ^ l * σ r ∈ ι.range) :
    ∃ y : A, ¬ t^m ∣ y ∧ ι y * (ι (t^m) ^ d * σ r) ∈ ι.range := by
  let j := (l-m*d).toNat
  have a : (j:ℤ) = l-m*d := Int.toNat_of_nonneg (sub_nonneg.mpr lo)
  have b : j < m := by rw [mul_add,mul_one] at hi; omega
  have z : ι t ≠ 0 := fun q => ht (hι (q.trans (map_zero ι).symm))
  refine ⟨t^j,fun k => b.not_ge ((pow_dvd_pow_iff ht u).mp k),?_⟩
  rw [map_pow,map_pow,← zpow_natCast,← zpow_natCast,← zpow_mul,← mul_assoc,
    ← zpow_add₀ z,a,sub_add_cancel]
  exact v

theorem finite_character (hι : Function.Injective ι) (a : ∀ p, σ (rat p) = ι (φ p))
    (ht : t ≠ 0) (u : ¬ IsUnit t) (e : φ g = t^m)
    (lo : m*d ≤ l) (hi : l < m*(d+1)) (v : ι t ^ l * σ r ∈ ι.range) :
    regular g (rat g ^ d * r) := by
  obtain ⟨y,h,k⟩ := separate_character hι ht u lo hi v
  rw [← e] at h k
  exact finite_end hι a h k

theorem infinity_character (hι : Function.Injective ι)
    (h : LineCover.Reciprocal (σ.comp (algebraMap K[X] (RatFunc K))) (ι.comp φ))
    (ht : t ≠ 0) (u : ¬ IsUnit t) (e : φ X = t^m)
    (lo : m*d ≤ l) (hi : l < m*(d+1)) (v : ι t ^ l * σ r ∈ ι.range) (hr : r ≠ 0) :
    r.intDegree ≤ d := by
  obtain ⟨y,b,k⟩ := separate_character hι ht u lo hi v
  rw [← e] at b k
  exact infinity_end h hι b k hr
end

end
end EPI.FastChain.Pole
