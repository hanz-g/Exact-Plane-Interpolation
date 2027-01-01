import EPIEllipticScalarJetLift

/-! Forward weighted tests along arbitrary arcs, including those with higher contact order. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}
local notation "P₀" => PowerSeries K

open EPI.Incidence.Coble.TwoWeights
variable {u : ℕ → ℕ} {t c b : PowerSeries K}


theorem test_tuple (h : s ∣ t) (c : P₀) (x : Coords K n) (v : flag s (fun i => u i.val) x) :
    test s c u (tuple t c x) := by
  intro i
  rw [tuple,shift_comp,one_mul,one_mul,neg_add_cancel,shift_id,powerScale,pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd h _) (v i)

theorem test_residue (h : Monotone u) (x : Coords K n) :
    test PowerSeries.X c u x ↔
    test PowerSeries.X (PowerSeries.C (PowerSeries.constantCoeff c)) u x := by
  apply test_congr PowerSeries.X_ne_zero _ h
  simp [PowerSeries.X_dvd_iff]

end
end EPI.Elliptic.Scalar
