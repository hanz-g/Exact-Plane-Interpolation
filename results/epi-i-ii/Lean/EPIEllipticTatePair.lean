import EPIEllipticSlowDeterminants
import EPIEllipticScalarExtension

/-! All higher coefficients of both periods and of the common fiber coordinate are unrestricted. -/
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

open PowerSeries
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {a : ℤ} {z : ℝ}

structure TateData (K : Type*) [Field K] (D : Coble.Div) (n : ℕ) where
  base : Fld →+* K
  label : Fin 9 → Fin 9
  low : (PowerSeries K)ˣ
  high : (PowerSeries K)ˣ
  trace : PowerSeries K
  left : (constantCoeff low.val)^2 = base (scalar D n label)^2
  right : (constantCoeff high.val)^2 = base (scalar D (n+1) label)^2
  common : (constantCoeff trace)^2 = base traceParam^2

def small (c : TateData K D n) (a : ℤ) (z : ℝ) :=
  full n (n-2*(numbers D).x) (n-(numbers D).x)
    (lower a (numbers D).x n z) c.low c.trace

def large (c : TateData K D n) (a : ℤ) (z : ℝ) :=
  full (n+1) (n+1-2*(numbers D).x) (n+1-(numbers D).x)
    (higher a (numbers D).x n z) c.high c.trace

theorem Both.units (q : Both D a n z) (g : Tests a (numbers D).x n z)
    (hn : 0 < n) (c : TateData K D n) :
    IsUnit (small c a z).det ∧ IsUnit (large c a z).det := by
  obtain ⟨A,i,x⟩ := square_lift c.base c.left
  obtain ⟨B,j,y⟩ := square_lift c.base c.right
  obtain ⟨X,k,t⟩ := square_lift c.base c.common
  obtain ⟨u,v⟩ := q c.label A B X i j k
  have p := g.squares
  have l := limiting_extend p.small c.base u
  have r := limiting_extend p.large c.base v
  rw [x,t] at l
  rw [y,t] at r
  exact ⟨full_unit p.small (by omega) hn l,full_unit p.large (by omega) (by omega) r⟩

end
end EPI.Elliptic
