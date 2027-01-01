import EPIEllipticBinaryDistinguishedChart

/-! Multiplying by one exponential reindexes every Taylor coefficient, including all factorial factors. -/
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


open Finset in
theorem shifted_germ {A : ℤ → L₀} {V : L₁} (w : Germ (P^2) 2 A V) (i k : ℕ) :
    HasSum (fun j : ℤ => coeff k (waveExp L₀ (2*j+i)) * (A j * ↑((P^2)^j)))
      (coeff k (V * waveExp L₀ (i:ℤ))) := by
  rw [coeff_mul]
  have z := hasSum_sum (s:=antidiagonal k) fun d _ =>
    (w d.1).mul_right (coeff d.2 (waveExp L₀ (i:ℤ)))
  apply z.congr_fun
  intro j
  rw [← waveAdd,coeff_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => by ring

omit [CharZero K] in
theorem gauge_power (K : Type*) [Field K] (h : ℤ) (n i : ℕ) :
    gauge K h n 1 ^ i = gauge K h n i := by
  rw [gauge,gauge,Nat.cast_one,mul_one,pow_one,mul_pow,← zpow_natCast
    ((parameter K).val ^ (-(h*n) : ℤ)),← zpow_mul,neg_mul]

end
end EPI.Elliptic.Binary
