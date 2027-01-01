import EPIPaperICobleWeightedAssociatedGradedIndependence
import Mathlib.RingTheory.PowerSeries.Basic
import Lean.Elab.Tactic.Omega

/-! Paper I §13.3: a (1,2)-weighted leading symbol has a well-defined leading coefficient under
a genuine power-series substitution of the respective orders 1 and 2. The original native chart
homomorphism and its two orders are inputs to this algebraic readback, not consequences of it. -/

namespace EPIPaperI.CobleWeightedPowerSeriesReadback
open EPIPaperI.CobleWeightedCartierLift
open EPIPaperI.CobleWeightedAssociatedGradedIndependence
set_option autoImplicit false
noncomputable section

universe u v
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]
local notation "PS" => PowerSeries S
local notation "w" => (PowerSeries.X : PS)

/-- Direct preservation of the actual weighted ideal by a chart substitution. -/
theorem powerSeries_X_pow_dvd_of_mem_weight
    (φ : R →+* PS) (U V : R) (u₀ v₀ : PS)
    (hU : φ U = w * u₀) (hV : φ V = w ^ 2 * v₀)
    (n : ℕ) (f : R) (hf : f ∈ weightIdeal U V n) :
    w ^ n ∣ φ f := by
  let D : Ideal PS := Ideal.span (Set.singleton (w ^ n))
  have h : weightIdeal U V n ≤ Ideal.comap φ D := by
    change Ideal.span (weightMonomials U V n) ≤ Ideal.comap φ D
    apply Ideal.span_le.mpr
    rintro x ⟨a,b,hab,rfl⟩
    change φ (U ^ a * V ^ b) ∈ D
    apply Ideal.mem_span_singleton.mpr
    rw [map_mul, map_pow, map_pow, hU, hV]
    have hfactor : (w * u₀) ^ a * (w ^ 2 * v₀) ^ b =
        w ^ (a + 2*b) * (u₀ ^ a * v₀ ^ b) := by
      simp only [mul_pow, pow_mul, pow_add]
      ac_rfl
    rw [hfactor]
    obtain ⟨r, hr⟩ := pow_dvd_pow w hab
    exact ⟨r * (u₀ ^ a * v₀ ^ b), by rw [hr, mul_assoc]⟩
  exact Ideal.mem_span_singleton.mp (h hf)

/-- Every coefficient strictly below the filtration index vanishes. -/
theorem powerSeries_coeff_zero_of_mem_weight
    (φ : R →+* PS) (U V : R) (u₀ v₀ : PS)
    (hU : φ U = w * u₀) (hV : φ V = w ^ 2 * v₀)
    (n : ℕ) (f : R) (hf : f ∈ weightIdeal U V n) (i : ℕ) (hi : i < n) :
    PowerSeries.coeff i (φ f) = 0 :=
  PowerSeries.X_pow_dvd_iff.mp
    (powerSeries_X_pow_dvd_of_mem_weight φ U V u₀ v₀ hU hV n f hf) i hi

/-- The recursively ordered original coefficient family is preserved. -/
theorem homogeneousWeightLift_map (φ : R →+* S) (U V : R)
    (n : ℕ) (c : ℕ → R) :
    φ (homogeneousWeightLift U V n c) =
      homogeneousWeightLift (φ U) (φ V) n (fun j => φ (c j)) := by
  induction n using Nat.twoStepInduction generalizing c with
  | zero => rfl
  | one => simp only [homogeneousWeightLift, map_mul]
  | more n ih _ =>
    simp only [homogeneousWeightLift, map_add, map_mul, map_pow, ih]

/-- Scaling the two generators by a common element of weights 1 and 2
scales the homogeneous lift exactly by its weight. -/
theorem homogeneousWeightLift_weight_scale (s U V : R)
    (n : ℕ) (c : ℕ → R) :
    homogeneousWeightLift (s * U) (s ^ 2 * V) n c =
      s ^ n * homogeneousWeightLift U V n c := by
  induction n using Nat.twoStepInduction generalizing c with
  | zero => simp only [homogeneousWeightLift, pow_zero, one_mul]
  | one =>
    simp only [homogeneousWeightLift, pow_one]
    ac_rfl
  | more n ih _ =>
    simp only [homogeneousWeightLift, ih, mul_pow, pow_add, mul_add]
    ac_rfl

/-- If f represents a homogeneous weight-n symbol modulo the next
weighted ideal, the literal coefficient of w^n is the same symbol
with its coefficients and normal factors reduced at w=0. -/
theorem powerSeries_coeff_eq_weighted_symbol
    (φ : R →+* PS) (U V : R) (u₀ v₀ : PS)
    (hU : φ U = w * u₀) (hV : φ V = w ^ 2 * v₀)
    (n : ℕ) (c : ℕ → R) (f : R)
    (hf : f - homogeneousWeightLift U V n c ∈ weightIdeal U V (n+1)) :
    PowerSeries.coeff n (φ f) =
      homogeneousWeightLift (PowerSeries.constantCoeff u₀)
        (PowerSeries.constantCoeff v₀) n
        (fun j => PowerSeries.constantCoeff (φ (c j))) := by
  have hz := powerSeries_coeff_zero_of_mem_weight φ U V u₀ v₀ hU hV (n+1)
    (f - homogeneousWeightLift U V n c) hf n (Nat.lt_succ_self n)
  have he : PowerSeries.coeff n (φ f) =
      PowerSeries.coeff n (φ (homogeneousWeightLift U V n c)) := by
    apply sub_eq_zero.mp
    simpa only [map_sub] using hz
  rw [he, homogeneousWeightLift_map, hU, hV, homogeneousWeightLift_weight_scale]
  let p : PS := homogeneousWeightLift u₀ v₀ n (fun j => φ (c j))
  change PowerSeries.coeff n (w ^ n * p) = _
  have hn : PowerSeries.coeff n (w ^ n * p) = PowerSeries.constantCoeff p := by
    simpa only [Nat.zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (PowerSeries.coeff_X_pow_mul p n 0)
  exact hn.trans (homogeneousWeightLift_map (PowerSeries.constantCoeff (R := S))
    u₀ v₀ n (fun j => φ (c j)))

end
end EPIPaperI.CobleWeightedPowerSeriesReadback
