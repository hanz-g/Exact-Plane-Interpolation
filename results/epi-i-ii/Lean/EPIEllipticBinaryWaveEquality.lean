import EPIEllipticBinaryReindexedTaylor

/-! Identify the one-variable binary expansion of the parity extension with the Taylor expansion of the scalar input, after the diagonal change of variables. -/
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
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


open scoped Classical

local notation "L₁" => PowerSeries L₀

open EPI.Elliptic.TateLine (Germ Centre BinaryKernel ScalarKernel)
open EPI.Elliptic.Homogeneous (form)
variable {u : P₀ˣ}


theorem wave_exp_power (K : Type*) [Field K] [CharZero K] (i : ℕ) :
    waveExp K 1 ^ i = waveExp K (i:ℤ) := by
  induction i with
  | zero => rw [pow_zero,Nat.cast_zero,waveZero]
  | succ i ih => rw [pow_succ,ih,waveAdd,Nat.cast_succ]

theorem shift_power (h : ℤ) (n i : ℕ) (P : L₀ˣ) :
    shiftUnit h n P ^ i = C (gauge K h n i * P.val^i) * waveExp L₀ i := by
  rw [shiftUnit,mul_pow,← map_pow,mul_pow,gauge_power,wave_exp_power]

theorem wave_germ (h N : ℤ) (i : Fin (n+1)) {V : L₁}
    (g : Germ (P^2) 2 (A i) V) :
    wave N P (doubleIndex h N A) i = V * shiftUnit h n P ^ i.val := by
  apply PowerSeries.ext
  intro k
  rw [wave,coeff_mk,shift_power,mul_left_comm,coeff_C_mul]
  apply HasSum.tsum_eq
  apply (stride (i.val-N) (fun j w => by
    have a : ¬ Even (j+N-i.val) := by simp only [Int.even_iff] at w ⊢;omega
    rw [doubleIndex,ite_eq_right a,mul_zero])).mp
  apply ((shifted_germ g i.val k).mul_left _).congr_fun
  intro j
  rw [show 2*j+((i.val:ℤ)-N) = 2*j+i.val-N by omega,double_at,moment,
    sub_add_cancel,waveCoeff,Units.val_zpow_eq_zpow_val,Units.val_pow_eq_pow_val,
    ← zpow_natCast P.val 2,← zpow_mul,zpow_add₀ P.ne_zero,zpow_natCast]
  push_cast
  ring

end
end EPI.Elliptic.Binary
