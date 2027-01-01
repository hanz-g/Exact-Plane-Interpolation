import EPIEllipticBinaryUnivariate

/-! Binary form of the unfiltered Taylor map on the paper's original torus. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}
open Matrix
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {D : Coble.Div} {l : ℕ → ℤ} (s : Torus K D)


abbrev univariate (n : ℕ) :=
  waves n ((n:ℤ)-2*(numbers D).x) ((n:ℤ)-(numbers D).x) (unitMap (includePS K) (s.rho n))

def asCharacters (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (q : 0 < n) :
    univariate s n ≃ₗ[L₀] s.characters n :=
  scalarEquiv _ q (step_pos b q) (step_cast b) (by ring)

def binaryRows (x : univariate s n) : Rows L₀ n :=
  fun j => substitute s.trace (step n ((n:ℤ)-2*(numbers D).x)) (wave ((n:ℤ)-(numbers D).x) s.root x.val) j.val

theorem convergence (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (q : 0 < n) (x : univariate s n) :
    Expansion ((n:ℤ)-(numbers D).x) s.root x.val (wave ((n:ℤ)-(numbers D).x) s.root x.val) := by
  let y := asCharacters s b q x
  exact base_sum b q (A:=x.val) (Y:=s.germ n y.val) (ξ:=s.trace) (s.represents b q (c:=y.val) y.property)

theorem as_rows (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (q : 0 < n) (x : univariate s n) :
    s.taylor b q (asCharacters s b q x) = binaryRows s x := by
  funext j
  let y := asCharacters s b q x
  exact (convergence s b q x).taylor (step_pos b q) (Y:=s.germ n y.val) (ξ:=s.trace)
    (s.represents b q (c:=y.val) y.property) _ (Nat.le_of_lt_succ j.isLt)

end
end EPI.Elliptic.Binary
