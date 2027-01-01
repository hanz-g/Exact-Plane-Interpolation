import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Operations

/-! Affine charts of a blowup. In the domain case the degree-zero part
    of the localized Rees algebra is the subalgebra A[I/f] of Frac(A). -/
namespace BiranII
open Module
noncomputable section
variable {A L : Type*} [CommRing A] [Field L]
  [Algebra A L] [IsFractionRing A L] (I : Ideal A) (f : A)

def reesChart (L : Type*) [Field L] [Algebra A L] : Subalgebra A L :=
  Algebra.adjoin A {z | ∃ a ∈ I, z = algebraMap A L a / algebraMap A L f}

def fractionForm (z : L) : Prop :=
  ∃ r : ℕ, ∃ a ∈ I ^ r, z * (algebraMap A L f)^r = algebraMap A L a

omit [IsFractionRing A L] in
theorem chart_power {a : A} (r : ℕ) (ha : a ∈ I ^ r) :
    algebraMap A L a / (algebraMap A L f)^r ∈ reesChart I f L := by
  induction r generalizing a with
  | zero =>
    rw [pow_zero,div_one]
    exact Subalgebra.algebraMap_mem _ _
  | succ r ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro b hb c hc
      rw [map_mul,pow_succ,← div_mul_div_comm]
      exact mul_mem (ih hb) (Algebra.subset_adjoin ⟨c,hc,rfl⟩)
    · intro b c hb hc
      rw [map_add,add_div]
      exact add_mem hb hc

omit [IsFractionRing A L] in
theorem fraction_sum (hf : f ∈ I) {x y : L} (hx : fractionForm I f x)
    (hy : fractionForm I f y) : fractionForm I f (x+y) := by
  obtain ⟨r,a,ha,h⟩ := hx
  obtain ⟨s,b,hb,g⟩ := hy
  refine ⟨r+s,a*f^s+f^r*b,?_,?_⟩
  · rw [pow_add]
    exact add_mem (Ideal.mul_mem_mul ha (Ideal.pow_mem_pow hf _))
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow hf _) hb)
  · rw [pow_add,map_add,map_mul,map_mul,map_pow,map_pow,← h,← g]
    ring

omit [IsFractionRing A L] in
theorem fraction_product {x y : L} (hx : fractionForm I f x)
    (hy : fractionForm I f y) : fractionForm I f (x*y) := by
  obtain ⟨r,a,ha,h⟩ := hx
  obtain ⟨s,b,hb,g⟩ := hy
  refine ⟨r+s,a*b,?_,?_⟩
  · rw [pow_add]
    exact Ideal.mul_mem_mul ha hb
  · rw [pow_add,map_mul,← h,← g]
    ring

theorem chart_fraction (hf : f ∈ I) (hf' : f ≠ 0) {z : L} (h : z ∈ reesChart I f L) :
    fractionForm I f z := by
  have e : algebraMap A L f ≠ 0 := fun he => hf' (IsFractionRing.to_map_eq_zero_iff.mp he)
  unfold reesChart at h
  induction h using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨a,ha,rfl⟩ := hz
    exact ⟨1,a,by rwa [pow_one],by rw [pow_one,div_mul_cancel₀ _ e]⟩
  | algebraMap a => exact ⟨0,a,by simp,by rw [pow_zero,mul_one]⟩
  | add x y _ _ hx hy => exact fraction_sum I f hf hx hy
  | mul x y _ _ hx hy => exact fraction_product I f hx hy
end
end BiranII
