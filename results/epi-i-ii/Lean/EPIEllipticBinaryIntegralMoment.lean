import EPIEllipticBinaryDistinguished

/-! Decay in the coefficient ring gives every moment at once, including negative characters. -/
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

theorem moment_sum (P : P₀ˣ) (a : Decay f) (N : ℤ) (k : ℕ) :
    Summable (fun d => moment N (point P) d k * includePS K (f d)) := by
  have b := (a.weigh fun d => (P^(d+N)).val * ((d+N : ℤ) : P₀)^k).summable
  have u := (b.hasSum.map (includePS K) laurent_continuous).summable.mul_right
    ((k.factorial : L₀)⁻¹)
  apply u.congr
  intro d
  rw [Function.comp_apply,map_mul,map_mul,map_pow,map_intCast,moment,← Units.val_zpow_eq_zpow_val,
    point,← map_zpow,div_eq_mul_inv]
  change includePS K (f d) * (includePS K (P^(d+N)).val * _) * _ =
    includePS K (P^(d+N)).val * (_ * _) * includePS K (f d)
  ring

end
end EPI.Elliptic.Binary
