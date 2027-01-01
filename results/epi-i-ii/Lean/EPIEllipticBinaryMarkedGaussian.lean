import EPIEllipticBinaryParitySummation

/-! The two Laurent sums at p = u² are the even and odd coordinates of the distinguished fibre. Both the sign and the fourth root of q are fixed. -/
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
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical


open EPI.Elliptic.TateLine (Germ Centre BinaryKernel ScalarKernel)
open EPI.Elliptic.Homogeneous (form)
variable {u : P₀ˣ}


theorem theta_even (u : P₀ˣ) (v : 0 < t) :
    HasSum (fun j : ℤ => (nome K t).val^(j*j) * ((point u^2).val)^j)
      (constantCoeff (theta (traceAt u) t 0)) := by
  apply (theta_parity (a:=0) u v 0 (by simp)).congr_fun
  intro j
  rw [nome,Units.val_zpow_eq_zpow_val,Units.val_pow_eq_pow_val,← zpow_mul,
    ← zpow_natCast ((point u).val) 2,← zpow_mul,add_zero,mul_comm _ ((parameter K).val^_)]
  push_cast
  ring_nf

theorem theta_odd (u : P₀ˣ) (v : 0 < t) :
    HasSum (fun j : ℤ => (nome K t).val^(j*(j-1)) * ((point u^2).val)^j)
      ((parameter K).val^(-(t:ℤ)) * (point u).val * constantCoeff (theta (traceAt u) t 1)) := by
  apply ((theta_parity (a:=1) u v (-1) (by rw [Int.even_iff];decide)).mul_left
    ((parameter K).val^(-(t:ℤ)) * (point u).val)).congr_fun
  intro j
  symm
  have u1 : (point u).val * (point u).val^(2*j+(-1:ℤ)) = ((point u^2).val)^j := by
    rw [Units.val_pow_eq_pow_val,← zpow_natCast ((point u).val) 2,← zpow_mul]
    have d := (zpow_add₀ (point u).ne_zero 1 (2*j+(-1:ℤ))).symm
    rw [zpow_one] at d
    rw [d]
    congr 1
    omega
  have u2 : (parameter K).val^(-(t:ℤ)) * (parameter K).val^((t:ℤ)*(2*j+(-1:ℤ))^2) =
      (nome K t).val^(j*(j-1)) := by
    rw [nome,Units.val_zpow_eq_zpow_val,← zpow_mul,← zpow_add₀ (parameter K).ne_zero]
    congr 1
    ring
  rw [mul_comm ((point u).val^_),mul_mul_mul_comm,u1,u2]

end
end EPI.Elliptic.Binary
