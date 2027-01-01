import EPIEllipticTatePair
import EPIEllipticUnadjustedRanks

/-! The two exact rank equalities of I (5.3) on the normalized Tate series, for the original jet lengths. -/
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

open Module LinearMap
variable {S : Type*} [Field S]

def shortTest (c : TateData K D n) (a : ℤ) (z : ℝ) (f : PowerSeries K →+* S) :=
  table n (n-2*(numbers D).x) (n-(numbers D).x)
    (lower a (numbers D).x n z) (rows a z 1) c.low c.trace f

def longTest (c : TateData K D n) (a : ℤ) (z : ℝ) (f : PowerSeries K →+* S) :=
  table (n+1) (n+1-2*(numbers D).x) (n+1-(numbers D).x)
    (higher a (numbers D).x n z) (rows a z 0) c.high c.trace f

theorem Both.formal_ranks (q : Both D a n z) (g : Tests a (numbers D).x n z)
    (hn : 0 < n) (c : TateData K D n) (f : PowerSeries K →+* S) :
    finrank S (ker (shortTest c a z f)) = 0 ∧
      (finrank S (ker (longTest c a z f)) : ℤ) =
        (n+1:ℤ)-a-(numbers D).x-loss a (numbers D).x (n+1) z := by
  obtain ⟨s,t⟩ := q.units g hn c
  have p := g.squares
  have u := rows_large (o:=0) (n:=n+1) g.nonneg (by simpa using g.gap)
  exact ⟨table_injective s p.drop f,
    (table_kernel t p.add (fun i t => by linarith [u i t]) f).trans p.extra⟩

end
end EPI.Elliptic
