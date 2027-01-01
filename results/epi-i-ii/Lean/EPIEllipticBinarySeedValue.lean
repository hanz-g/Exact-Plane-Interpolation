import EPIEllipticBinaryAtTheta

/-! The normalized distinguished section at a marked unit has the two complementary theta values. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

def markedWave (P : P₀ˣ) (t : ℕ) := wave (n:=1) 1 (point P) (seed K t)

theorem seed_value [CharZero K] (P : P₀ˣ) (q : 0 < t) :
    constantCoeff (markedWave P t 0) =
      (point P).val * constantCoeff (theta (traceAt P) t 1) ∧
    constantCoeff (markedWave P t 1) =
      -((point P).val * constantCoeff (theta (traceAt P) t 0)) := by
  have l (d : ℤ) : moment 1 (point P) d 0 = (point P).val * (point P).val ^ d := by
    simp [moment,zpow_add₀ (point P).ne_zero,mul_comm]
  constructor
  · rw [markedWave,wave,← coeff_zero_eq_constantCoeff_apply,coeff_mk]
    apply HasSum.tsum_eq
    apply ((theta_at P q 1).mul_left (point P).val).congr_fun
    intro d
    simp only [l,seed,ite_true,mul_assoc]
  rw [markedWave,wave,← coeff_zero_eq_constantCoeff_apply,coeff_mk]
  apply HasSum.tsum_eq
  apply ((theta_at P q 0).mul_left (point P).val).neg.congr_fun
  intro d
  simp [l,seed,mul_assoc]

end
end EPI.Elliptic.Binary
