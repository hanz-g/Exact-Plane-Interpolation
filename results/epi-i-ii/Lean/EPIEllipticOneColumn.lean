import EPIPaperICommonLatticeNoObstruction

/-! The lower Euler inequality forces one additional base coefficient to suffice on translated diagonals. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Incidence.Image EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Normal
open EPI.Mixed Filter Topology
open EPI.Tail (r α β root_bounds)
open Module LinearMap PowerSeries EPI.Incidence.Coble.SmoothingWithArcs
open scoped LaurentSeries
variable {K : Type*} [Field K] {D : Coble.Div} {a : ℤ} {z : ℝ} {n : ℕ}
variable {b : ℕ} {m : ℝ}


theorem nonneg_floorSum (b : ℕ) (v : 0 ≤ z) : 0 ≤ EPI.Tail.floorSum b z := by
  unfold EPI.Tail.floorSum
  exact Finset.sum_nonneg fun i _ => Int.floor_nonneg.mpr (by positivity)

theorem RangeData.half (h : RangeData D m a b z) (p : 0 < b) :
    (b:ℤ) ≤ 2*(a+(numbers D).x)+1 := by
  have x := loss_twice a (numbers D).x b z
  have y := nonneg_floorSum b h.pos.le
  have r := h.low
  by_contra! k
  have j : 2*a+2*(numbers D).x-b+1 < 0 := by omega
  have t := mul_neg_of_pos_of_neg (show (0:ℤ) < b by omega) j
  omega

def shortHeight (D : Coble.Div) (a : ℤ) (b : ℕ) :=
  max a.toNat ((b:ℤ)/2-(numbers D).x+1).toNat

theorem RangeData.one_column (h : RangeData D m a b z) (p : 0 < b) :
    a.toNat ≤ shortHeight D a b ∧ shortHeight D a b ≤ a.toNat + 1 := by
  have := h.half p
  unfold shortHeight
  omega

theorem diagonal_negative (D : Coble.Div) (a : ℤ) {b n : ℕ} (l : n ≤ b) :
    2*(n:ℤ)-4*((numbers D).x+shortHeight D a b) < 0 := by
  unfold shortHeight
  omega

end
end EPI.Elliptic
