import EPIEllipticBinaryUnfold

/-! At a unit root the trace theta value is the Laurent character sum. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

def point (P : P₀ˣ) : L₀ˣ := Units.map (includePS K) P

theorem theta_at [CharZero K] (P : P₀ˣ) (q : 0 < t) (a : ℤ) :
    HasSum (fun d : ℤ => (point P).val ^ d * includePS K (atom K t a d))
      (constantCoeff (theta (traceAt P) t a)) := by
  have u := (unfold_sum P (atom_decay q a) (atom_even _ _)).map (includePS K) laurent_continuous
  rw [theta,onFibre,← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
  apply u.congr_fun
  intro d
  rw [Function.comp_apply,map_mul,mul_comm,← Units.val_zpow_eq_zpow_val,point,← map_zpow]
  rfl

end
end EPI.Elliptic.Binary
