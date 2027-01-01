import EPIPaperICommonIndexWidth

/-! The variance identity, necessity and sufficiency and the one-section case -/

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
/-! The exact scalar identity in the variance corollary, without rounding terms -/
variable {S T : ℕ}

def variance (q : TenOrders) := ∑ i, ((q i:ℝ)-average q)^2

theorem variance_eq (q : TenOrders) (d : ℕ) :
    variance q = radius (realOrders q)^2 - ((d:ℝ)-gap q d)^2 := by
  have e := Effective.Ten.shift (signed q) 0
  rw [Effective.Ten.pythagoras,(actual_scale q).1] at e
  rw [← signed_gap,Effective.Ten.gap,Effective.Ten.projected,sub_sub_cancel]
  simp only [Effective.Ten.deviation,(actual_scale q).2.1,signed,Int.cast_natCast,zero_pow
    (by decide : (2:ℕ)≠0),mul_zero,add_zero] at e
  exact e

def scalar (q : TenOrders) (d : ℕ) :=
  2*(d:ℝ)*(gap q d-drift) - (gap q d^2-EPI.Tail.r*gap q d+variance q)

theorem scalar_exact (q : TenOrders) (d : ℕ) :
    scalar q d = 2*(euler (planeData q d):ℝ)-2 := by
  have h : EPI.Tail.r*((d:ℝ)-gap q d) = ∑ i,(q i:ℝ) := by
    rw [gap,sub_sub_cancel,mul_div_cancel₀ _ root_pos.ne']
  rw [← plane_index,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,scalar,drift,
    variance_eq q d]
  linarith only [h,actual_cost q d]

theorem scalar_criteria (q : TenOrders) (d : ℕ) :
    (0 ≤ scalar q d ↔ Kdot (planeData q d) ≤ EPI.Incidence.Coble.norm (planeData q d)) ∧
    (scalar q d = 0 ↔ euler (planeData q d) = 1) := by
  rw [scalar_exact]
  have a : 0 ≤ 2*(euler (planeData q d):ℝ)-2 ↔ (1:ℤ) ≤ euler (planeData q d) := by
    rw [← Int.cast_le (R:=ℝ),Int.cast_one]
    constructor <;> intro h <;> linarith only [h]
  have b : 2*(euler (planeData q d):ℝ)-2 = 0 ↔ (euler (planeData q d):ℝ) = 1 := by
    constructor <;> intro h <;> linarith only [h]
  have t := twice_euler (planeData q d)
  rw [a,b]
  exact ⟨by omega,by norm_cast⟩
end

section
/-! Variance tests for nonvanishing and uniqueness, with an explicit degree cutoff -/
variable {S T : ℕ}

theorem Formula.variance_test (h : Formula q d) (g : EPI.Ten.VeryGeneral v) :
    (Effective v (planeData q d) ↔ 0 ≤ scalar q d) ∧
    (EPI.Ten.Sections q v d 1 ↔ scalar q d = 0) := by
  refine ⟨(h.effectivity g).trans (scalar_criteria q d).1.symm,?_⟩
  rw [(scalar_criteria q d).2,← plane_index]
  constructor
  · intro e
    have p := (h.sections g).1.symm.trans e.1
    omega
  intro t
  have p : tri (d+1)-BiranII.jetLength q = 1 := by omega
  rw [← p]
  exact h.sections g

theorem bounded_gap (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper)
    (g : EPI.Ten.VeryGeneral v) {B : ℝ} (b : |gap q d| ≤ B) (l : 1581139 ≤ d)
    (u : B ≤ 0.0000000903125*d) :
    (Effective v (planeData q d) ↔
      2*(d:ℝ)*(gap q d-drift) ≥ gap q d^2-EPI.Tail.r*gap q d+variance q) ∧
    (EPI.Ten.Sections q v d 1 ↔
      2*(d:ℝ)*(gap q d-drift) = gap q d^2-EPI.Tail.r*gap q d+variance q) := by
  have r := (gap_large_degree.{0} s h l ((le_trans (le_abs_self _) b).trans u)).1
  have t := r.variance_test g
  rw [scalar,sub_nonneg,sub_eq_zero] at t
  exact t
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
