import BiranIILocalizedEquiv
import Mathlib.Algebra.Divisibility.Hom
import Mathlib.RingTheory.Ideal.Maps

/-! Powers of the extended ideal on a blow-up chart. The A-algebra
isomorphism parameter lets the same proof apply to the localization
model and to the canonical chart supplied by a blow-up construction. -/
namespace BiranII
noncomputable section
variable {A L B : Type*} [CommRing A] [Field L] [Algebra A L] [IsFractionRing A L]
  [CommRing B] [Algebra A B] {I : Ideal A} {f : A}
  (hf : f ≠ 0) (e : B ≃ₐ[A] reesChart I f L)

include hf e in
theorem chart_dvd_test (a : A) (k : ℕ) :
    algebraMap A B f ^ k ∣ algebraMap A B a ↔
      algebraMap A L a / algebraMap A L f ^ k ∈ reesChart I f L := by
  rw [← map_dvd_iff e, map_pow, e.commutes, e.commutes]
  have nz : algebraMap A L f ≠ 0 := fun h => hf (IsFractionRing.to_map_eq_zero_iff.mp h)
  constructor
  · rintro ⟨r,hr⟩
    have h : algebraMap A L a = algebraMap A L f ^ k * r :=
      congrArg Subtype.val hr
    rw [h,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero k nz)]
    exact r.property
  · intro h
    refine ⟨⟨_,h⟩, Subtype.ext ?_⟩
    change algebraMap A L a = algebraMap A L f ^ k * (algebraMap A L a / algebraMap A L f ^ k)
    exact (mul_div_cancel₀ _ (pow_ne_zero k nz)).symm

include hf e in
theorem chart_exceptional_ideal (hi : f ∈ I) :
    I.map (algebraMap A B) = Ideal.span {algebraMap A B f} := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha => ?_) ?_
  · apply Ideal.mem_span_singleton.mpr
    have g := (chart_dvd_test hf e a 1).mpr
      (chart_power I f (L := L) (a := a) 1 (by rwa [pow_one]))
    rwa [pow_one] at g
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ hi

include hf e in
theorem chart_power_test (hi : f ∈ I) (a : A) (k : ℕ) :
    algebraMap A B a ∈ (I ^ k).map (algebraMap A B) ↔
      algebraMap A L a / algebraMap A L f ^ k ∈ reesChart I f L := by
  rw [Ideal.map_pow,chart_exceptional_ideal hf e hi,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact chart_dvd_test hf e a k

end
end BiranII
