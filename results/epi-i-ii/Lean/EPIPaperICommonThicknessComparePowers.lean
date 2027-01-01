import EPIPaperICommonThicknessConcavity
import Mathlib.RingTheory.PowerSeries.Inverse

/-! I, §7.1. A simple transverse coordinate and a product identity modulo one further power determine the exact disk order. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Powers of the base parameter are visible along a transverse component. -/
variable {A : Type u} [CommRing A] [IsDomain A] {a b : A} {r : PowerSeries K →+* A}
variable {z : PowerSeries K} {m : ℕ}

omit [IsDomain A] in
theorem see_parameter (p : Prime b)
    (d : b ∣ r z) : PowerSeries.X ∣ z := by
  by_contra w
  have hu : IsUnit z := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (fun h => w (PowerSeries.X_dvd_iff.mpr h)))
  exact p.not_isUnit (isUnit_of_dvd_unit d (hu.map r))

theorem see_power (p : Prime b) (e : r PowerSeries.X = a * b) (h : ¬ b ∣ a)
    (d : b^m ∣ r z) : PowerSeries.X^m ∣ z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    obtain ⟨w,rfl⟩ := see_parameter p ((dvd_pow_self b (Nat.succ_ne_zero m)).trans d)
    rw [map_mul,e,mul_comm a,mul_assoc,pow_succ',mul_dvd_mul_iff_left p.ne_zero] at d
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (crossed_power (n:=1) p h (by rw [pow_one]; exact d)))
end

section
/-! I, §7.1. The order on the last internal component and the transverse end coordinate determine the smoothing order. -/
variable {A : Type u} [CommRing A] [IsDomain A] {a b : A} {r : PowerSeries K →+* A}
variable {z : PowerSeries K} {m : ℕ}

/-- The first nonzero coefficient is visible modulo just one further power.
In particular the parameter cannot vanish to infinite order. -/
theorem exact_power (p : Prime b) (e : r PowerSeries.X = a * b) (h : ¬ b ∣ a)
    {s : A} (hs : ¬ b ∣ s)
    (d : b^(m+1) ∣ b^m * s - r z) :
    (∃ w, IsUnit w ∧ z = PowerSeries.X^m * w) ∧ ∃ v, b ∣ s - a^m * v := by
  have u : b^m ∣ r z := by
    have v := (pow_dvd_pow b (Nat.le_succ m)).trans d
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_right (b^m) s) v
  obtain ⟨w,rfl⟩ := see_power p e h u
  rw [pow_succ,map_mul,map_pow,e,mul_pow,mul_comm (a^m),mul_assoc,← mul_sub,
    mul_dvd_mul_iff_left (pow_ne_zero m p.ne_zero)] at d
  refine ⟨⟨w,?_,rfl⟩,r w,d⟩
  rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
  intro f
  have m₁ := map_dvd r (PowerSeries.X_dvd_iff.mpr f)
  rw [e] at m₁
  have m₂ := dvd_mul_of_dvd_right ((dvd_mul_left b a).trans m₁) (a^m)
  exact hs (by simpa only [sub_add_cancel] using dvd_add d m₂)

theorem last_cut (p : Prime b) (e : r PowerSeries.X = a * b) (h : ¬ b ∣ a)
    {s v : A} (hs : ¬ b ∣ s) (hv : IsUnit v)
    (d : b^(m+2) ∣ b^m * s * (b*v) - r z) :
    (∃ w, IsUnit w ∧ z = PowerSeries.X^(m+1) * w) ∧ ∃ l, b ∣ s - a^(m+1) * l := by
  rw [mul_mul_mul_comm,← pow_succ] at d
  obtain ⟨t,l,g⟩ := exact_power p e h (mt hv.dvd_mul_right.mp hs) d
  obtain ⟨v',rfl⟩ := hv
  refine ⟨t,l * ↑(v'⁻¹),v'.isUnit.dvd_mul_right.mp ?_⟩
  rw [sub_mul,mul_assoc,mul_assoc,Units.inv_mul,mul_one]
  exact g
end

end
end EPI.FastChain.Thickness
