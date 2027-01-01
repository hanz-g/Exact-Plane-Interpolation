import EPIEllipticRawRanks
import EPIEllipticActualPeriods

/-! Both tests come from a single point and a single degree-zero line. The sign and all powers follow from (5.5). -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Normal
variable {K : Type*} [Field K]

open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)

open PowerSeries Module
variable {D : Coble.Div} {A : Powers} {z : ℚ}

structure Torus (K : Type*) [Field K] (D : Coble.Div) where
  base : Fld →+* K
  label : Fin 9 → Fin 9
  pointRoot : (PowerSeries K)ˣ
  line : (PowerSeries K)ˣ
  start : constantCoeff pointRoot.val = base (w ^ (-2:ℤ))
  lineStart : constantCoeff line.val = base (scalar D 0 label)

theorem scalar_step (D : Coble.Div) (n : ℤ) (σ : Fin 9 → Fin 9) :
    scalar D n σ = scalar D 0 σ * (w^(-2:ℤ))^n := by
  unfold scalar
  rw [mul_right_comm,← zpow_mul,← zpow_add₀ w_ne]
  congr 2
  ring

namespace Torus
variable (s : Torus K D)

def point := s.pointRoot^2
def trace := s.pointRoot.val + (s.pointRoot⁻¹).val
def factor (n : ℤ) : (PowerSeries K)ˣ :=
  (-1 : (PowerSeries K)ˣ)^(n-(numbers D).x) * s.line * s.pointRoot^n

theorem trace_constant : constantCoeff s.trace = s.base traceParam := by
  rw [trace,map_add,coeff_inverse,s.start,← map_inv₀,← map_add]
  congr 1
  rw [traceParam,zpow_neg,zpow_ofNat,inv_inv,inv_pow,add_comm]

theorem factor_square (n : ℤ) :
    constantCoeff (s.factor n).val ^ 2 = s.base (scalar D n s.label) ^ 2 := by
  have u : constantCoeff (s.pointRoot ^ n).val =
      (constantCoeff s.pointRoot.val)^n := by
    change (unitMap constantCoeff (s.pointRoot^n)).val = (unitMap constantCoeff s.pointRoot).val ^ n
    rw [← Units.val_zpow_eq_zpow_val (unitMap constantCoeff s.pointRoot) n,
      unitMap,map_zpow]
    rfl
  have y : ((-1:(PowerSeries K)ˣ)^(n-(numbers D).x)) ^ 2 = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm, zpow_mul,zpow_natCast,neg_sq,one_pow,one_zpow]
  rw [factor,Units.val_mul,Units.val_mul,map_mul,map_mul,mul_pow,mul_pow,
    ← map_pow,← Units.val_pow_eq_pow_val,y,Units.val_one,map_one,one_mul,
    s.lineStart,u,s.start,scalar_step D n s.label,map_mul,map_zpow₀ s.base (w^(-2:ℤ)) n,mul_pow]

end Torus

end
end EPI.Elliptic
