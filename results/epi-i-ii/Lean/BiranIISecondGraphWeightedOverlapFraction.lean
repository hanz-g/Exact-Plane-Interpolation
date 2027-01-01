import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-! Cross multiplication for the exact positive pivot-weight overlap formula.
No non-zero-divisor restriction on the two pivots is used. -/
namespace BiranII.SecondGraphWeightedOverlapFraction
set_option autoImplicit false
universe u
noncomputable section

def powDen {R : Type u} [CommRing R] (c : R) (m : ℕ) :
    Submonoid.powers c := ⟨c ^ m, ⟨m, rfl⟩⟩

theorem weighted_overlap_fraction_difference {R : Type u} [CommRing R]
    (f g w y z : R) (m n : ℕ)
    (h : w * f ^ n = y * g ^ m - z * f ^ m) :
    Localization.mk (y * g ^ (m + n)) (powDen (f * g) (m + n)) -
        (Localization.mk (g * g) (powDen (f * g) 1)) ^ n *
          Localization.mk (z * f ^ (m + n)) (powDen (f * g) (m + n)) =
      Localization.mk w (powDen (f * g) m) := by
  rw [Localization.mk_pow, Localization.mk_mul, Localization.sub_mk]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [powDen, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one, pow_add, mul_pow]
  calc
    _ = ((f ^ m) ^ 2 * (g ^ m) ^ 2 * (f ^ n) ^ 2 * (g ^ n) ^ 3) *
          (y * g ^ m - z * f ^ m) := by ring
    _ = _ := by rw [← h]; ring

end
end BiranII.SecondGraphWeightedOverlapFraction
