import EPIEllipticLocalCoordinate

/-! Paper I, §5.2. An arbitrary centered formal fiber coordinate and a unit frame give exactly the same finite jet test. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open PowerSeries
variable {K : Type*} [Field K] {n i j t k : ℕ} {m : ℕ → ℤ}

variable {g v : PowerSeries (PowerSeries K)}

theorem LocalChange.frame (h : LocalChange v g) (n : ℕ) :
    Frame n (chartEntry v g) where
  cost _ _ _ _ _ a := h.cost a
  main i _ := by
    rw [h.diagonal]
    exact mul_ne_zero h.unit (pow_ne_zero _ h.tangent)

def evaluateFrame (v g : PowerSeries (PowerSeries K)) (n : ℕ) (x : ℕ → PowerSeries K) :=
  v * ∑ j ∈ range (n+1), g^j * PowerSeries.C (x j)

theorem chart_formula (v g : PowerSeries (PowerSeries K)) (n : ℕ) (x : ℕ → PowerSeries K) :
    (fun i => coeff i (evaluateFrame v g n x)) = combineRows n (chartEntry v g) x := by
  funext i
  simp only [evaluateFrame,combineRows,chartEntry,Finset.mul_sum,← mul_assoc,map_sum,coeff_mul_C]

theorem LocalChange.jet_iff (h : LocalChange v g) (s : Stair n m) (x : ℕ → PowerSeries K) :
    FlatJet n m (fun i => coeff i (evaluateFrame v g n x)) ↔ FlatJet n m x := by
  rw [chart_formula]
  exact (h.frame n).invariant s

theorem LocalChange.original_rows (h : LocalChange v g) {z : ℝ} (p : 0 ≤ z) (q : z ≤ 1/2)
    (a : ℤ) (n o : ℕ) (x : ℕ → PowerSeries K) :
    FlatJet n (rows a z o) (fun i => coeff i (evaluateFrame v g n x)) ↔
    FlatJet n (rows a z o) x :=
  h.jet_iff (rows_gentle p q n o a).stair x

end
end EPI.Elliptic
