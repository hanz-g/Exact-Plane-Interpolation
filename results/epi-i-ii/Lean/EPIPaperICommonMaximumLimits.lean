import EPIPaperICommonPellLimits

/-! The actual limsup from the mixed strip and liminf from the homogeneous input -/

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
/-! The actual maximum on a very general blowup is one of two adjacent totals -/
variable {S T : ℕ}

open EPI.TenTotals

def optimum (d : ℕ) : ℕ := sSup {S | Possible d S}

def maxGap (d : ℕ) := shortfall d (optimum d)

theorem upper_nagata (h : EPI.Ten.Nagata.Cofinal) (p : Possible d S) :
    S ≤ answer d+1 := by
  obtain ⟨q,rfl,t⟩ := p
  have u : (∑ i,q i)^2 ≤ 10*d^2 :=
    le_of_not_gt fun n => t.ne' (EPI.Ten.Nagata.cofinal_iff.mp h q d n)
  have k : ((∑ i,q i:ℕ):ℝ) ≤ (d:ℝ)*EPI.Tail.r := by
    have r := root_pos
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,EPI.Tail.square,mul_comm]
    exact_mod_cast u
  have z : ∑ i,q i < answer d+2 := by exact_mod_cast k.trans_lt (above_answer d)
  omega

theorem opt_bounds (h : EPI.Ten.Nagata.Cofinal) (d : ℕ) :
    answer d ≤ optimum d ∧ optimum d ≤ answer d+1 := by
  have u : answer d+1 ∈ upperBounds {S | Possible d S} := fun _ p => upper_nagata h p
  have p : Possible d (answer d) := possible_of_pos (TenTotals.positive d)
  exact ⟨le_csSup ⟨_,u⟩ p,csSup_le ⟨_,p⟩ u⟩

theorem opt_geometric (g : EPI.Ten.VeryGeneral v) (d : ℕ) :
    sSup {S | GeometricTotal v d S} = optimum d := by
  simp only [geometric_iff g,optimum]

theorem Cut.value (h : Cut d) : optimum d = answer d :=
  h.maximum.isLUB.sSup_eq

theorem Cut.same (h : Cut d) : maxGap d = topGap d := by rw [maxGap,h.value,topGap]

theorem full_center (h : EPI.Ten.Nagata.Cofinal)
    (p : 10*d^2 < (answer d+1)^2) : Cut d := by
  intro q b
  apply formula_of_empty
  apply EPI.Ten.Nagata.cofinal_iff.mp h
  have y : answer d < ∑ i,q i :=
    lt_of_not_ge fun m => b.not_gt (last_iff.mpr m)
  exact p.trans_le (Nat.pow_le_pow_left y 2)

theorem threshold_center (h : EPI.Ten.Nagata.Cofinal) : optimum 1581139 = 5000000 := by
  have q : EPI.TenTotals.answer 1581139 = 5000000 := by decide +kernel
  exact (full_center h (d:=1581139) (by rw [q]; decide +kernel)).value.trans q
end

section
/-! The upper limit requires only the mixed strip, including at the first excluded total -/
variable {S T : ℕ}

open EPI.TenTotals

theorem fifth (t : TenTotals.Trace d S 5) (e : EPI.TenTotals.index d S = 0) :
    S%10 = 5 := by
  have h := TenTotals.complete_square d S
  rw [e] at h
  have u : 10*(d:ℤ)*(d+3)+25 = ((S:ℤ)+5)^2+5 := by exact_mod_cast t
  have q : (((S%10:ℕ):ℤ)-5)^2 = 0 := by linarith only [h,u]
  have y := sq_eq_zero_iff.mp q
  omega

theorem gap_compare (s : MixedStrip .large) (d : ℕ) : maxGap d ≤ topGap d := by
  unfold topGap maxGap shortfall
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (by exact_mod_cast (opt_bounds s.nagata d).1) root_pos.le) _

theorem upper_cofinal (s : MixedStrip .large) (N : ℕ) :
    ∃ d ≥ N, drift+1/EPI.Tail.r < maxGap d := by
  obtain ⟨d,n,t,e⟩ := upper_sequence (max N 1581139)
  obtain ⟨l,m⟩ := max_le_iff.mp n
  have z : ¬10 ∣ answer d+1 := by have := fifth t e;omega
  have c := (s.totals_iff m).mpr (EqualTest.of_mixed z)
  have h := (endpoint_signs t).2 rfl
  rw [shortfall,Nat.cast_add,Nat.cast_one,add_div] at h
  refine ⟨d,l,?_⟩
  rw [maxGap,c.value,shortfall]
  linarith only [h]

theorem maximum_limsup (s : MixedStrip .large) :
    limsup maxGap atTop = drift+1/EPI.Tail.r := by
  apply le_antisymm
  · rw [← upper_limit,limsup_eq,limsup_eq]
    apply csInf_le_csInf
    · refine ⟨drift+1/EPI.Tail.r,fun z e => ?_⟩
      obtain ⟨N,w⟩ := eventually_atTop.mp e
      obtain ⟨d,l,y⟩ := upper_cofinal s N
      exact y.le.trans (w d l)
    · refine ⟨drift+1/EPI.Tail.r+1,?_⟩
      filter_upwards [small_error (by norm_num : (0:ℝ)<1)] with d b
      linarith only [(top_bounds d).2,b]
    intro z p
    exact Eventually.mono p fun d b => (gap_compare s d).trans b
  rw [limsup_eq]
  apply le_csInf
  · refine ⟨drift+1/EPI.Tail.r+1,?_⟩
    filter_upwards [small_error (by norm_num : (0:ℝ)<1)] with d b
    linarith only [(top_bounds d).2,b,gap_compare s d]
  intro z e
  obtain ⟨N,w⟩ := eventually_atTop.mp e
  obtain ⟨d,l,y⟩ := upper_cofinal s N
  exact y.le.trans (w d l)

theorem maximum_liminf (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper) :
    liminf maxGap atTop = drift := by
  refine Eq.trans (liminf_congr ?_) lower_limit
  filter_upwards [eventually_ge_atTop 1581139] with d l
  exact ((s.totals_iff l).mpr (EqualTest.of_strip h d)).same
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
