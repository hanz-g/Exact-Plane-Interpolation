import EPIEllipticOneMultiplier

/-! One pair of series for both powers. The multiplier uses the original point p and line V. -/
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

namespace Torus
variable (s : Torus K D)

def data (n : ℕ) : TateData K D n where
  base := s.base
  label := s.label
  low := s.factor n
  high := s.factor (n+1)
  trace := s.trace
  left := s.factor_square _
  right := s.factor_square _
  common := by rw [s.trace_constant]

def rho (n : ℤ) :=
  (-1:(PowerSeries K)ˣ)^(n-(numbers D).x) * s.line * s.point^(numbers D).x

theorem factor_eq (n : ℤ) : s.factor n = s.rho n * s.pointRoot^(n-2*(numbers D).x) := by
  rw [factor,rho,point]
  conv_rhs => rw [mul_assoc,← zpow_natCast,← zpow_mul,← zpow_add]
  rw [show (↑(2:ℕ):ℤ)*(numbers D).x + (n-2*(numbers D).x) = n by omega]

def root : (LaurentSeries K)ˣ := unitMap (includePS K) s.pointRoot

theorem twist_eq (n : ℤ) :
    twist (n-2*(numbers D).x) (s.factor n) s.root = unitMap (includePS K) (s.rho n) := by
  rw [twist,factor_eq]
  unfold root unitMap
  rw [map_mul,map_zpow, mul_div_cancel_right]

def space (A : Powers) (z : ℚ) (n o : ℕ) :=
  theta n (n-2*(numbers D).x) (n-(numbers D).x) (rows A.a z o) (parameter K)
    (unitMap (includePS K) (s.rho n)) s.root (includePS K s.trace)

theorem space_eq (A : Powers) (z : ℚ) (n o : ℕ) :
    s.space A z n o = rawTest D A z n o (s.factor n) s.root s.trace := by
  rw [rawTest,rawSpace,twist_eq,space]

theorem adjacent (n : ℤ) : s.rho (n+1) = -s.rho n := by
  rw [rho,rho,show n+1-(numbers D).x = n-(numbers D).x+1 by ring,
    zpow_add,zpow_one,mul_neg_one,neg_mul,neg_mul]

end Torus

end
end EPI.Elliptic
