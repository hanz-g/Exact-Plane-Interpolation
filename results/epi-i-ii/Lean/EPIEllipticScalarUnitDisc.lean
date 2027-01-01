import EPIPaperIScalarAtlasCutoff

/-! Reflection of all finite orders through an unramified pointed disc map. No compatibility between residue field presentations needs to be supplied. -/
namespace EPI.Elliptic.Scalar
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwoWeights PowerSeries
variable {K S : Type*} [Field K] [Field S] {n : ℕ} {u : ℕ → ℕ}
    {l : ℕ → ℤ} {t b c : PowerSeries K} {v : Rows K n}


theorem pull_order {φ : PowerSeries K →+* PowerSeries S}
    (b : φ X ∣ X) (h : X^n ∣ φ t) : X^n ∣ t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have k : X ∣ φ t := (dvd_pow_self X (Nat.succ_ne_zero _)).trans h
    have l : X ∣ t := by
      rw [X_dvd_iff]
      by_contra c
      have g : IsUnit t := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr c)
      exact irreducible_X.not_isUnit (isUnit_of_dvd_unit k (g.map φ))
    obtain ⟨t,rfl⟩ := l
    rw [pow_succ',map_mul] at h
    have w : φ X * X^n ∣ φ X * φ t := (mul_dvd_mul_right b _).trans h
    have ne : φ X ≠ 0 := by
      intro c
      rw [c,zero_dvd_iff] at b
      exact X_ne_zero b
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left ne).mp w))

theorem remove_frame {d : ℕ} {φ : PowerSeries K →+* PowerSeries S}
    (b : φ X ∣ X) {g r : PowerSeries S} (u : IsUnit g) (v : IsUnit r)
    (h : X^n ∣ g * (φ t * r^d)) : X^n ∣ t := by
  apply pull_order b
  rw [mul_comm (φ t),← mul_assoc] at h
  exact (u.mul (v.pow d)).dvd_mul_left.mp h

end
end EPI.Elliptic.Scalar
