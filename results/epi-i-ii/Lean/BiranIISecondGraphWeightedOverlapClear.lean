import BiranIISecondGraphWeightedOverlapFraction
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-! Clearing the exact native positive-weight overlap fractions. The
regularity used here is only that of the two actual pivots. -/
namespace BiranII.SecondGraphWeightedOverlapClear
open BiranII.SecondGraphWeightedOverlapFraction
open scoped nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u

theorem weighted_actual_overlap_fractions_clear {R : Type u} [CommRing R]
    (f g y z : R) (m l n : ℕ) (hf : f ∈ R⁰) (hg : g ∈ R⁰)
    (h : Localization.mk (y * g ^ m) (powDen (f * g) m) =
      (Localization.mk (g * g) (powDen (f * g) 1)) ^ n *
        Localization.mk (z * f ^ l) (powDen (f * g) l)) :
    g ^ l * (f ^ n * y) = f ^ m * (g ^ n * z) := by
  rw [Localization.mk_pow, Localization.mk_mul] at h
  have hd : Submonoid.powers (f * g) ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mul_mem hf hg)
  have h0 := (Localization.r_iff_of_le_nonZeroDivisors hd _ _ _ _).mp
    (Localization.mk_eq_mk_iff.mp h)
  simp only [powDen, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one, mul_pow] at h0
  let c := f ^ l * (g ^ n * g ^ m)
  have hc : c ∈ R⁰ := mul_mem (pow_mem hf l) (mul_mem (pow_mem hg n) (pow_mem hg m))
  have hc' : c * (g ^ l * (f ^ n * y)) = c * (f ^ m * (g ^ n * z)) := by
    calc
      _ = (y * g ^ m) * ((f ^ n * g ^ n) * (f ^ l * g ^ l)) := by dsimp [c]; ring
      _ = (f ^ m * g ^ m) * ((g ^ n * g ^ n) * (z * f ^ l)) := h0
      _ = _ := by dsimp [c]; ring
  apply sub_eq_zero.mp
  apply mem_nonZeroDivisors_iff_left.mp hc
  exact (mul_sub _ _ _).trans (sub_eq_zero.mpr hc')

end
end BiranII.SecondGraphWeightedOverlapClear
