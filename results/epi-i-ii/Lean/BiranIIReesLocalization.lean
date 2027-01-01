import BiranIIReesChart
import Mathlib.RingTheory.Localization.Away.Basic

/-! Comparison of a principal localization with the chart in the function field.
The nonzero denominator is needed for the map into the field. No normality or
smoothness assumption enters this comparison. -/
namespace BiranII
noncomputable section

variable {A : Type*} [CommRing A] (S L : Type*) [CommRing S] [Field L]
  [Algebra A S] [Algebra A L] [IsFractionRing A L] {f : A}
  [IsLocalization.Away f S] (hf : f ≠ 0)

def chartFraction : S →ₐ[A] L where
  toRingHom := IsLocalization.Away.lift f (g := algebraMap A L)
    (isUnit_iff_ne_zero.mpr (fun h => hf (IsFractionRing.to_map_eq_zero_iff.mp h)))
  commutes' := fun a => IsLocalization.Away.lift_eq _ _ a

theorem chart_fraction_injective : Function.Injective (chartFraction S L hf) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers f)
    (chartFraction S L hf).toRingHom).mpr
  intro x y
  refine ⟨fun h => congrArg _ h, fun h => ?_⟩
  change chartFraction S L hf (algebraMap A S x) =
    chartFraction S L hf (algebraMap A S y) at h
  rw [AlgHom.commutes,AlgHom.commutes] at h
  exact congrArg (algebraMap A S) (IsFractionRing.injective A L h)

variable (I : Ideal A)

theorem chart_fraction_mem (hi : f ∈ I) (z : S) :
    chartFraction S L hf z ∈ reesChart I f L ↔
      ∃ k : ℕ, ∃ a ∈ I ^ k, algebraMap A S f ^ k * z = algebraMap A S a := by
  constructor
  · intro h
    obtain ⟨k,a,ha,e⟩ := chart_fraction I f hi hf h
    refine ⟨k,a,ha,chart_fraction_injective S L hf ?_⟩
    rw [map_mul,map_pow,AlgHom.commutes,AlgHom.commutes,mul_comm]
    exact e
  · rintro ⟨k,a,ha,e⟩
    have h := congrArg (chartFraction S L hf) e
    rw [map_mul,map_pow,AlgHom.commutes,AlgHom.commutes,mul_comm] at h
    have nz : algebraMap A L f ≠ 0 := fun he => hf (IsFractionRing.to_map_eq_zero_iff.mp he)
    rw [(eq_div_iff (pow_ne_zero k nz)).mpr h]
    exact chart_power I f k ha

end
end BiranII
