import EPIEllipticBinaryAdmissiblePeriod

/-! The actual period and mark of the balanced test kill the scalar theta kernel. The assumptions are exactly those of the binary unit test. -/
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


open EPI.Elliptic.TateLine (Germ Centre BinaryKernel ScalarKernel)
open EPI.Elliptic.Homogeneous (form)
variable {u : P₀ˣ}

open WithZero
open scoped NNReal

attribute [local instance] laurentRank
open scoped Valued


def scalarPeriod (K : Type*) [Field K] (D : Coble.Div) (n : ℕ) :=
  nome K (step n ((n:ℤ)-2*(numbers D).x))

def scalarFactor (s : Torus K D) (n : ℕ) : L₀ˣ :=
  (s.root^2)^n / unitMap (includePS K) (s.rho n)

def scalarDegree (D : Coble.Div) (n : ℕ) : ℕ := ((n:ℤ)-(numbers D).x).toNat

theorem scalar_degree (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) :
    n < 2*scalarDegree D n ∧ (n:ℤ)-(scalarDegree D n:ℤ) = (numbers D).x := by
  have := b.height
  unfold scalarDegree
  omega

theorem scalar_vanish (b : Balanced n ((n:ℤ)-2*(numbers D).x) l) (p : 0 < n)
    (d : UnitTest s n l) :
    ScalarKernel (scalarPeriod K D n) (s.root^2) (scalarFactor s n) n
      (scalarDegree D n) l := by
  obtain ⟨r,h⟩ := scalar_degree b
  have t := step_pos b p
  refine TateLine.compare_kernels (small_nome K t) (marked_off s t) r
    b.gentle.stair (actual_centre s.pointRoot b p) ?_
  rw [scalarFactor,div_div_cancel,h]
  exact binary_comparison s b p d

end
end EPI.Elliptic.Binary
