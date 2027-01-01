import EPIEllipticScalarDiscTransport

/-! Normalize the ratio of the two generator frames at the mark. Independent scalar factors on the rows are absorbed in their spaces. -/
namespace EPI.Elliptic.Scalar
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwoWeights PowerSeries
variable {K S : Type*} [Field K] [Field S] {n : ℕ} {u : ℕ → ℕ}
    {l : ℕ → ℤ} {t b c : PowerSeries K} {v : Rows K n}


def adjusted (b : PowerSeries K) : PowerSeries K := b * C (constantCoeff b)⁻¹

theorem adjusted_value (r : constantCoeff b ≠ 0) : constantCoeff (adjusted b) = 1 := by
  simp [adjusted,r]

theorem adjusted_mem (W : Submodule K (PowerSeries K)) {z g : PowerSeries K} (i : ℕ)
    (h : g * (z * b^i) ∈ W) : g * (z * adjusted b^i) ∈ W := by
  have e := W.smul_mem ((constantCoeff b)⁻¹^i) h
  rw [smul_eq_C_mul,map_pow] at e
  rw [adjusted,mul_pow,← mul_assoc z,← mul_assoc g,mul_comm _ ((C _)^i)]
  exact e

theorem test.reframe (h : test X 1 (weights n l) v) (w : Stair n l)
    (φ : PowerSeries K →+* PowerSeries S) (o : X ∣ φ X)
    (g b : PowerSeries S) (e : constantCoeff b ≠ 0) :
    test X 1 (weights n l) (fun i => g * (φ (v i) * adjusted b^i.val)) := by
  have k := h.map φ o
  rw [map_one] at k
  have r : X ∣ adjusted b - 1 := by simp [X_dvd_iff,adjusted_value e]
  exact (k.diag (adjusted b) X_ne_zero r (weights_monotone w)).mul g

end
end EPI.Elliptic.Scalar
