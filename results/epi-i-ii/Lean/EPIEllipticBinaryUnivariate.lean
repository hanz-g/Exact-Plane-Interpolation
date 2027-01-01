import EPIEllipticBinaryWaveBasis

/-! All derivative sums of every base wave converge. The proof is by recovering them from the fibre coefficients. -/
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


def wave (N : ℤ) (P : L₀ˣ) (A : Fin (n+1) → ℤ → L₀) (i : Fin (n+1)) : PowerSeries L₀ :=
  PowerSeries.mk fun k => ∑' v, moment N P v k * A i v

omit [CharZero K] in
theorem Expansion.eq_wave (a : Expansion N P A U) : U = wave N P A := by
  funext i
  apply PowerSeries.ext
  intro k
  rw [wave,coeff_mk,(a i k).tsum_eq]

def step (n : ℕ) (h : ℤ) := h.toNat * n

theorem step_pos (b : Balanced n h l) (q : 0 < n) : 0 < step n h :=
  Nat.mul_pos (by have := b.height; omega) q

theorem step_cast (b : Balanced n h l) : (step n h : ℤ) = h*n := by
  rw [step,Nat.cast_mul,Int.toNat_of_nonneg b.height.le]

theorem base_sum (b : Balanced n h l) (q : 0 < n)
    (y : Represents n N P (includePS K ξ) (pack (step n h) A) Y) :
    Expansion N P A (wave N P A) := by
  have f := expansion (step_pos b q) y
  rwa [f.eq_wave] at f

end
end EPI.Elliptic.Binary
