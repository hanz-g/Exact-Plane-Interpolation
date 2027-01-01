import EPIPaperICommonPoleRegularWeight
import EPIPaperICommonLineCoverSignedOverlap

/-! I, §7.1. Read a signed pole from the finite branch or the inverse coordinate at infinity. A residual factor strictly below a coarse parameter is harmless. -/

namespace EPI.FastChain.Pole
noncomputable section
set_option autoImplicit false
open Finset Polynomial
universe u
variable {K : Type u} [Field K] {r s : RatFunc K} {g : K[X]}

section
/-! I, §7.1. Regularity on a finite formal branch implies the rational pole bound, with either sign. -/
variable {A L : Type u} [CommRing A] [Field L] {φ : K[X] →+* A}
    {ι : A →+* L} {σ : RatFunc K →+* L}

theorem local_integral (hι : Function.Injective ι) (a : ∀ p, σ (rat p) = ι (φ p))
    {y : A} (u : ¬ φ g ∣ y) (v : ι y * σ r ∈ ι.range) : regular g r := by
  obtain ⟨s,hs⟩ := v
  have w : φ r.denom ∣ y * φ r.num := by
    refine ⟨s,hι ?_⟩
    rw [map_mul,map_mul,hs,← a,← a]
    have e : rat r.num = r * rat r.denom :=
      (div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).mp r.num_div_denom
    rw [e,map_mul]
    ac_rfl
  have k := (r.isCoprime_num_denom.symm.map φ).dvd_of_dvd_mul_right w
  exact fun t => u ((map_dvd φ t).trans k)

theorem finite_end (hι : Function.Injective ι) (a : ∀ p, σ (rat p) = ι (φ p))
    {y : A} (u : ¬ φ g ∣ y) {d : ℤ}
    (v : ι y * (ι (φ g) ^ d * σ r) ∈ ι.range) :
    regular g (rat g ^ d * r) := by
  apply local_integral hι a u
  rwa [map_mul,map_zpow₀,a]
end

section
/-! I, §7.1. The reciprocal chart expresses the signed pole order via the reverse polynomials of numerator and denominator. -/
variable {A L : Type u} [CommRing A] [Field L] {φ : K[X] →+* A}
    {ι : A →+* L} {σ : RatFunc K →+* L}
variable (h : LineCover.Reciprocal (σ.comp (algebraMap K[X] (RatFunc K))) (ι.comp φ))

theorem reverse_primitive (φ : K[X] →+* A) {p : K[X]} (a : p ≠ 0) :
    IsCoprime (φ X) (φ p.reverse) := by
  have k : ¬ X - C (0:K) ∣ p.reverse := by
    rw [dvd_iff_isRoot,IsRoot,← coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr a
  have e := ((irreducible_X_sub_C (0:K)).coprime_iff_not_dvd.mpr k).map φ
  rw [map_zero,sub_zero] at e
  exact e

include h in
theorem reverse_chart (p : K[X]) :
    ι (φ X) ^ p.natDegree * σ (rat p) = ι (φ p.reverse) := by
  have w : ι (φ X) * σ (rat X) = 1 := h.symm.inverse
  have k : ι (φ p.reverse) * σ (rat X) ^ p.natDegree = σ (rat p) :=
    h.reflect (f:=p) le_rfl
  rw [← k,mul_left_comm,← mul_pow,w,one_pow,mul_one]

include h in
theorem degree_chart (r : RatFunc K) :
    ι (φ X) ^ r.intDegree * σ r * ι (φ r.denom.reverse) = ι (φ r.num.reverse) := by
  have e : rat r.num = r * rat r.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).mp r.num_div_denom
  have k : ι (φ X) ≠ 0 := h.symm.unit.ne_zero
  rw [← reverse_chart h r.denom,← reverse_chart h r.num,e,map_mul,
    mul_mul_mul_comm,← zpow_natCast,← zpow_add₀ k]
  rw [RatFunc.intDegree,sub_add_cancel,zpow_natCast]
end

section
/-! I, §7.1. A regular coefficient in the formal chart at infinity forces the exact upper bound on the rational degree. -/
variable {A L : Type u} [CommRing A] [Field L] {φ : K[X] →+* A}
    {ι : A →+* L} {σ : RatFunc K →+* L}
variable (h : LineCover.Reciprocal (σ.comp (algebraMap K[X] (RatFunc K))) (ι.comp φ))

include h in
theorem infinity_end (hι : Function.Injective ι) {y : A} (u : ¬ φ X ∣ y) {d : ℤ}
    (v : ι y * (ι (φ X) ^ d * σ r) ∈ ι.range) (hr : r ≠ 0) : r.intDegree ≤ d := by
  obtain ⟨x,hx⟩ := v
  by_contra! w
  have k : ι (φ X) ≠ 0 := h.symm.unit.ne_zero
  let n := (r.intDegree-d-1).toNat
  have e : r.intDegree = (1:ℤ) + n + d := by unfold n; omega
  apply u
  apply (reverse_primitive φ (RatFunc.num_ne_zero hr)).dvd_of_dvd_mul_right
  refine ⟨φ X ^ n * x * φ r.denom.reverse,hι ?_⟩
  rw [map_mul,← degree_chart h r,e,zpow_add₀ k,zpow_add₀ k,zpow_one,zpow_natCast]
  rw [_root_.map_mul,_root_.map_mul,_root_.map_mul,_root_.map_pow,hx]
  ac_rfl
end

end
end EPI.FastChain.Pole
