import EPIWeightedStepProfile
import EPIWeightedBinaryFrame
import EPIPaperIMarkedLengths

/-! Paper I §6.1. The 3P direction suffices for both original fast filtrations. -/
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

variable {n o j : ℕ} {a b c d : PowerSeries K}

def fastRows (A : Powers) (z : ℚ) (o : ℕ) := rows A.b (z:ℝ)⁻¹ o

theorem fast_steps (h : Contact A z) (n o : ℕ) : Steps 3 n (fastRows A z o) := by
  have w : 0 < (z:ℝ) := by linarith only [h.lower]
  apply floor_steps _ _ _ (inv_nonneg.mpr w.le)
  rw [inv_le_iff_one_le_mul₀ w]
  norm_num
  linarith only [h.lower]

theorem fast_change (h : Contact A z) (n o : ℕ)
    (u : IsUnit (a*d-b*c)) (l : PowerSeries.X^3 ∣ b) (x : ℕ → PowerSeries K) :
    FlatJet n (fastRows A z o) (fun i => coeff i (changeBinary n a b c d x)) ↔
    FlatJet n (fastRows A z o) x :=
  (fast_steps h n o).change (by decide) u l x

theorem fast_order (t : Contact A z) (e : n+o=A.a.toNat) (k : j ≤ n) :
    (fastRows A z o j).toNat =
    TwoWeights.order z.den z.num.toNat A.a.toNat A.b.toNat (n-j) := by
  have s : (↑(o+j:ℕ):ℝ)*(z:ℝ)⁻¹ = (↑(z.den*(o+j):ℕ):ℝ)/z.num.toNat := by
    rw [← t.numerator.2,inv_div,Nat.cast_mul,← mul_div_assoc,mul_comm]
  have r : A.b = A.b.toNat := by have := t.right; omega
  rw [fastRows,rows,TwoWeights.order,show A.a.toNat-(n-j) = o+j by omega,
    ← Nat.cast_add,s,Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_ediv]
  nth_rw 1 [r]
  rw [Int.toNat_sub]

end
end EPI.Elliptic
