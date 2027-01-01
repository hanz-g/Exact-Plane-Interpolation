import EPIEllipticBinaryMarkedGaussian

/-! The centre condition at the true marked fibre follows from the two Gaussian sums. No formal theta identification is assumed. -/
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
local notation "L₂" => PowerSeries (PowerSeries L₀)

open EPI.Elliptic.TateLine (Germ Centre BinaryKernel ScalarKernel)
open EPI.Elliptic.Homogeneous (form)
variable {u : P₀ˣ}


def shiftUnit (h : ℤ) (n : ℕ) (P : L₀ˣ) : L₁ :=
  C (gauge K h n 1 * P.val) * waveExp L₀ 1

def firstChart (ξ : P₀) (t : ℕ) : L₂ :=
  PowerSeries.map (C : L₀ →+* L₁) (theta ξ t 0)

def secondChart (ξ : P₀) (h : ℤ) (n : ℕ) (P : L₀ˣ) : L₂ :=
  C (shiftUnit h n P) * PowerSeries.map (C : L₀ →+* L₁) (theta ξ (step n h) 1)

theorem actual_centre (u : P₀ˣ) (b : Balanced n h l) (p : 0 < n) :
    Centre (nome K (step n h)) (point u^2)
      (firstChart (traceAt u) (step n h)) (secondChart (traceAt u) h n (point u)) := by
  refine ⟨_,_,theta_odd u (step_pos b p),theta_even u (step_pos b p),?_⟩
  have cm (w : L₁) : constantCoeff (PowerSeries.map (C : L₀ →+* L₁) w) =
      C (constantCoeff w) := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
  simp only [firstChart,secondChart,shiftUnit,map_mul,constantCoeff_C,
    cm,waveStart,gauge,Nat.cast_one,mul_one,pow_one,step_cast b]
  ring

end
end EPI.Elliptic.Binary
