import EPIPaperICommonAbsoluteCriterion
import EPIPaperICommonBalancedRoot

/-! Attainability of all totals and a quantitative estimate on both sides -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation
open EPI.Tail (U root_bounds floorSum)
open EPI.Tail.Middle (admissible)
open Filter Topology Module Finset
universe u
variable {D : Div} {P : Powers} {z : ℚ} {K : Type u} [Field K]
variable {v : Ten → K × K} {m : ℝ}
open EPI.Moment.Rotation.Wide

open EPI.Mixed.Effective
open EPI.Incidence.Marked
variable {j : Row} {g : Strip} {i : ℤ}
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.IntegralSpecialization

open EPI.Quartet.Criteria
variable {q : TenOrders} {d l : ℕ}

section
/-! A shrinking error on either side of the real balance threshold -/
variable {S T : ℕ}

def drift := (EPI.Tail.r-3)/2

def shortfall (d S : ℕ) := (d:ℝ)-S/EPI.Tail.r

def errorTerm (d : ℕ) := 1/(8*(d:ℝ)+8)

theorem gap_total (q : TenOrders) (d : ℕ) :
    gap q d = shortfall d (∑ i,q i) := by
  rw [gap,shortfall,Nat.cast_sum]

theorem shifted_total (d S : ℕ) :
    shortfall d S-drift = (d:ℝ)+3/2-((S:ℝ)+5)/EPI.Tail.r := by
  have t : (5:ℝ)/EPI.Tail.r = EPI.Tail.r/2 := by
    rw [div_eq_iff root_pos.ne']
    linarith only [EPI.Tail.square]
  rw [shortfall,drift,add_div,t]
  ring

theorem below_edge (p : EPI.TenTotals.index d S ≤ 0) :
    shortfall d S < drift+errorTerm d := by
  have b : 10*(d:ℝ)*(d+3)+20 ≤ ((S:ℝ)+5)^2 := by
    exact_mod_cast EPI.TenTotals.boundary p
  let y := ((S:ℝ)+5)/EPI.Tail.r
  have s : ((d:ℝ)+3/2)^2 - 1/4 ≤ y^2 := by
    rw [show y=((S:ℝ)+5)/EPI.Tail.r from rfl,div_pow,EPI.Tail.square]
    linarith only [b]
  have r := root_pos
  have t : (d:ℝ)+1/2 < y := by
    apply lt_of_pow_lt_pow_left₀ 2 (by unfold y;positivity)
    linarith only [s,Nat.cast_nonneg (α:=ℝ) d]
  rw [add_comm drift,← sub_lt_iff_lt_add,shifted_total,errorTerm,lt_div_iff₀ (by positivity)]
  change ((d:ℝ)+3/2-y)*(8*d+8)<1
  by_cases h : 0 < (d:ℝ)+3/2-y
  · linarith only [s,mul_lt_mul_of_pos_right t h]
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (by positivity))
    (by norm_num)

theorem above_edge (p : 0 < EPI.TenTotals.index d S) :
    drift-errorTerm d < shortfall d S := by
  have b : ((S:ℝ)+5)^2 ≤ 10*(d:ℝ)*(d+3)+25 := by
    exact_mod_cast EPI.TenTotals.upper p
  let y := ((S:ℝ)+5)/EPI.Tail.r
  have s : y^2 ≤ ((d:ℝ)+3/2)^2+1/4 := by
    rw [show y=((S:ℝ)+5)/EPI.Tail.r from rfl,div_pow,EPI.Tail.square]
    linarith only [b]
  rw [sub_lt_comm,← neg_sub,shifted_total,errorTerm,lt_div_iff₀ (by positivity)]
  change -((d:ℝ)+3/2-y)*(8*d+8)<1
  by_cases h : 0 < -((d:ℝ)+3/2-y)
  · have t : (d:ℝ)+1/2 < y := by linarith only [h]
    linarith only [s,mul_lt_mul_of_pos_right t h]
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (by positivity))
    (by norm_num)
end

section
/-! Attainable sums form exactly the positive balanced interval under exactness on its complement -/
variable {S T : ℕ}

open EPI.TenTotals

theorem narrow (l : 500000 ≤ d) (p : TenTotals.index d S ≤ 0) :
    shortfall d S < 0.08114 := by
  have h : 500000 ≤ (d:ℝ) := by exact_mod_cast l
  have y : errorTerm d < 0.00000025 := by
    rw [errorTerm,div_lt_iff₀ (by positivity)]
    linarith only [h]
  have t := below_edge p
  rw [drift] at t
  linarith only [t,y,root_bounds.2]

/-- Checking exactness only on the excluded side of the wall suffices. -/
def Cut (d : ℕ) : Prop :=
  ∀ q : TenOrders, TenTotals.index d (∑ i,q i) ≤ 0 → Formula q d

def Possible (d S : ℕ) : Prop :=
  ∃ q : TenOrders, (∑ i,q i) = S ∧ 0 < genericDim q (d+1)

theorem attain (p : 0 < TenTotals.index d S) :
    0 < genericDim (TenTotals.list S) (d+1) := by
  refine lt_of_lt_of_le ?_ (expected_le _ _)
  rw [TenTotals.cost_list]
  exact Nat.sub_pos_of_lt (index_pos.mp p)

theorem possible_of_pos (p : 0 < TenTotals.index d S) : Possible d S :=
  ⟨_,TenTotals.total S,attain p⟩

theorem Cut.bound (c : Cut d) (p : 0 < genericDim q (d+1)) :
    0 < TenTotals.index d (∑ i,q i) := by
  by_contra! h
  rw [(c q h).1] at p
  exact h.not_gt (index_pos.mpr ((TenTotals.minimum q).trans_lt (by omega)))

theorem Cut.possible (c : Cut d) : Possible d S ↔ 0 < TenTotals.index d S := by
  refine ⟨?_,possible_of_pos⟩
  rintro ⟨q,rfl,p⟩
  exact c.bound p

theorem Cut.interval (c : Cut d) : Possible d S ↔ S ≤ answer d :=
  c.possible.trans last_iff
end

section
/-! The maximum is attained by the stated ten entries on every very general plane -/
variable {S T : ℕ}

open EPI.TenTotals

def GeometricTotal (v : Ten → K × K) (d S : ℕ) : Prop :=
  ∃ q : TenOrders, (∑ i,q i) = S ∧ Effective v (planeData q d)

theorem geometric_iff (g : EPI.Ten.VeryGeneral v) :
    GeometricTotal v d S ↔ Possible d S := by
  simp only [GeometricTotal,Possible,plane_positive g]

theorem Cut.maximum (c : Cut d) :
    IsGreatest {S | Possible d S} (answer d) :=
  ⟨c.interval.mpr le_rfl,fun _ p => c.interval.mp p⟩

theorem Cut.actual (c : Cut d) (g : EPI.Ten.VeryGeneral v) :
    GeometricTotal v d S ↔ S ≤ answer d :=
  (geometric_iff g).trans c.interval

theorem Cut.geometric (c : Cut d) (g : EPI.Ten.VeryGeneral v) :
    IsGreatest {S | GeometricTotal v d S} (answer d) ∧
    IsGreatest {S | 0 < EPI.TenTotals.index d S} (answer d) ∧
    Effective v (planeData (EPI.TenTotals.list (answer d)) d) :=
  ⟨⟨(c.actual g).mpr le_rfl,fun _ p => (c.actual g).mp p⟩,EPI.TenTotals.greatest d,
    (plane_positive g).mpr (attain (EPI.TenTotals.positive d))⟩

theorem Cut.empty (c : Cut d) (h : answer d < ∑ i,q i) :
    genericDim q (d+1) = 0 :=
  Nat.eq_zero_of_not_pos fun p => h.not_ge (last_iff.mp (c.bound p))

theorem no_special (l : 500000 ≤ d)
    (p : EPI.TenTotals.index d (∑ i,q i) ≤ 0) : gap q d < 0.08114 := by
  rw [gap_total]
  exact narrow l p
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
