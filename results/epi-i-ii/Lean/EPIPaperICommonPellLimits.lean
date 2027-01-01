import EPIPaperICommonIndexWidth
import EPIPaperICommonPellEndpoints

/-! The two limiting endpoint values without a density argument -/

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
/-! The two Pell sequences approach the limiting interval from outside -/
variable {S T : ℕ}

open EPI.TenTotals

def topGap (d : ℕ) := shortfall d (answer d)

theorem top_bounds (d : ℕ) :
    drift-errorTerm d < topGap d ∧ topGap d < drift+1/EPI.Tail.r+errorTerm d :=
  ⟨above_edge (TenTotals.positive d),by
    unfold topGap
    linarith only [at_maximum d]⟩

theorem endpoint_signs {e : ℕ} (h : TenTotals.Trace d S e) :
    (e = 0 → shortfall d S < drift) ∧ (e = 5 → drift < shortfall d S) := by
  have y : 10*(d:ℝ)*(d+3)+25 = ((S:ℝ)+5)^2+e := by exact_mod_cast h
  have k : 10*((d:ℝ)+3/2)^2+2.5 =
      10*(((S:ℝ)+5)/EPI.Tail.r)^2+e := by
    rw [div_pow,EPI.Tail.square]
    linarith only [y]
  have p := root_pos
  have m := shifted_total d S
  constructor
  · intro t
    rw [t,Nat.cast_zero] at k
    have r : (d:ℝ)+3/2 < ((S:ℝ)+5)/EPI.Tail.r := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      linarith only [k]
    linarith only [m,r]
  intro t
  rw [t,Nat.cast_ofNat] at k
  have r : ((S:ℝ)+5)/EPI.Tail.r < (d:ℝ)+3/2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [k]
  linarith only [m,r]

theorem beyond (N : ℕ) :
    (∃ d ≥ N, topGap d < drift) ∧ (∃ d ≥ N, drift+1/EPI.Tail.r < topGap d) := by
  obtain ⟨i,a,t,_⟩ := lower_sequence N
  obtain ⟨k,b,u,_⟩ := upper_sequence N
  refine ⟨⟨i,a,(endpoint_signs t).1 rfl⟩,k,b,?_⟩
  have m := (endpoint_signs u).2 rfl
  rw [shortfall,Nat.cast_add,Nat.cast_one,add_div] at m
  rw [topGap,shortfall]
  linarith only [m]
end

section
/-! The arithmetic liminf and limsup with no density theorem -/
variable {S T : ℕ}

theorem small_error {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, errorTerm d < ε := by
  obtain ⟨n,t⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop n] with d l
  have y : 1/ε < (d:ℝ) := t.trans_le (by exact_mod_cast l)
  rw [errorTerm,div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ p]
  linarith only [y,Nat.cast_nonneg (α:=ℝ) d]

theorem lower_limit : liminf topGap atTop = drift := by
  have near (z : ℝ) (p : z < drift) :
      ∃ a : ℝ, (∀ᶠ d : ℕ in atTop, a ≤ topGap d) ∧ z < a := by
    refine ⟨(z+drift)/2,?_,by linarith only [p]⟩
    filter_upwards [small_error (show 0 < (drift-z)/2 by linarith only [p])] with d b
    linarith only [(top_bounds d).1,b]
  obtain ⟨a,b,_⟩ := near (drift-1) (by linarith)
  rw [liminf_eq]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨a,b⟩ ?_ near
  intro t v
  obtain ⟨N,w⟩ := eventually_atTop.mp v
  obtain ⟨d,l,y⟩ := (beyond N).1
  exact (w d l).trans y.le

theorem upper_limit : limsup topGap atTop = drift+1/EPI.Tail.r := by
  let r := drift+1/EPI.Tail.r
  have near (z : ℝ) (p : r < z) :
      ∃ a : ℝ, (∀ᶠ d : ℕ in atTop, topGap d ≤ a) ∧ a < z := by
    refine ⟨(z+r)/2,?_,by linarith only [p]⟩
    filter_upwards [small_error (show 0 < (z-r)/2 by linarith only [p])] with d b
    unfold r at b ⊢
    linarith only [(top_bounds d).2,b]
  obtain ⟨a,b,_⟩ := near (r+1) (by linarith)
  rw [limsup_eq]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨a,b⟩ ?_ near
  intro t v
  obtain ⟨N,w⟩ := eventually_atTop.mp v
  obtain ⟨d,l,y⟩ := (beyond N).2
  exact y.le.trans (w d l)
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
