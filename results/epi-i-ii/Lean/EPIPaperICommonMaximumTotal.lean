import EPIPaperICommonBalancedMaximum

/-! Determination of the maximum from degree 500000 and a single possible exception -/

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
/-! All failures of the predicted maximum must be at the first excluded total -/
variable {S T : ℕ}

open EPI.TenTotals

theorem first_excluded (d : ℕ) : EPI.TenTotals.index d (answer d+1) ≤ 0 :=
  le_of_not_gt fun p => (Nat.lt_succ_self _).not_ge (last_iff.mp p)

theorem above_answer (d : ℕ) : (d:ℝ)*EPI.Tail.r < (answer d:ℝ)+2 := by
  have p : errorTerm d ≤ 1/8 := by
    rw [errorTerm,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [Nat.cast_nonneg (α:=ℝ) d]
  have t := below_edge (first_excluded d)
  have e : shortfall d (answer d+1) < 0.21 := by
    rw [drift] at t
    linarith only [p,t,root_bounds.2]
  rw [shortfall,sub_lt_comm,Nat.cast_add,Nat.cast_one,lt_div_iff₀ root_pos] at e
  linarith only [e,root_bounds.2]

theorem MixedStrip.unique_total (s : MixedStrip j) (p : 0 < genericDim q (d+1))
    (h : EPI.TenTotals.index d (∑ i,q i) ≤ 0) : ∑ i,q i = answer d+1 := by
  have n : answer d < ∑ i,q i := lt_of_not_ge fun t => h.not_gt (last_iff.mpr t)
  have e : ∑ i,q i < answer d+2 := by
    exact_mod_cast lt_of_le_of_lt (s.center p) (above_answer d)
  omega

/-- The two angular inputs are used here only through the center inequality. -/
theorem MixedStrip.cut (s : MixedStrip j)
    (p : ∀ q : TenOrders, ∑ i,q i = answer d+1 → 0 < genericDim q (d+1) → Formula q d) :
    Cut d := by
  intro q h
  rcases Nat.eq_zero_or_pos (genericDim q (d+1)) with t|t
  · exact formula_of_empty t
  exact p q (s.unique_total t h) t

theorem varied_first (a : ¬10 ∣ answer d+1) (h : ∑ i,q i = answer d+1) : Varied q := by
  by_contra n
  have c (i : Ten) : q i = q 0 := Classical.byContradiction fun e => n ⟨i,0,e⟩
  apply a
  rw [← h,sum_congr (s₂:=univ) rfl (fun i _ => c i)]
  simp
end

section
/-! Only a single possible homogeneous exception is relevant at each degree -/
variable {S T : ℕ}

open EPI.TenTotals

def EqualTest (d : ℕ) : Prop :=
  ∀ b : ℕ, 10*b = answer d+1 → answer d+1 ≤ (d:ℝ)*EPI.Tail.r →
    genericDim (EPI.TenSmall.orders b) (d+1) = 0

theorem EqualTest.of_mixed (l : ¬10 ∣ answer d+1) : EqualTest d :=
  fun b h _ => (l ⟨b,h.symm⟩).elim

theorem EqualTest.of_strip (z : EPI.Ten.Nagata.StripUpper) (d : ℕ) : EqualTest d := by
  intro b t _
  let q := EPI.TenSmall.orders b
  have h : (∑ i,q i) = answer d+1 := by
    change (∑ _ : Ten,b) = _
    simpa using t
  have p := first_excluded d
  rw [← h] at p
  have y : ¬Varied q := by rintro ⟨i,j,k⟩; exact k rfl
  have m := (homogeneous_formula z y d).1
  have c := EPI.TenTotals.minimum q
  have u : tri (d+1) ≤ EPI.TenTotals.cost (∑ i,q i) := le_of_not_gt fun r => p.not_gt (index_pos.mpr r)
  exact m.trans (Nat.sub_eq_zero_of_le (u.trans c))

theorem EqualTest.needed (c : Cut d) : EqualTest d := by
  intro b t _
  refine c.empty ?_
  change answer d < ∑ _ : Ten,b
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem MixedStrip.cut_mixed (s : MixedStrip j) (z : EqualTest d)
    (p : ∀ q : TenOrders, ∑ i,q i = answer d+1 → Varied q → Formula q d) : Cut d := by
  refine s.cut fun q h l => ?_
  by_cases n : Varied q
  · exact p q h n
  have y : q = EPI.TenSmall.orders (q 0) :=
    funext fun i => Classical.byContradiction fun e => n ⟨i,0,e⟩
  have u : 10*q 0 = answer d+1 := by
    rw [← h]
    exact (show (∑ i,q i) = 10*q 0 from by
      conv_lhs => rw [y]
      change (∑ _ : Ten,q 0) = _
      simp).symm
  have a : ((answer d:ℝ)+1) ≤ (d:ℝ)*EPI.Tail.r := by
    have r := s.center l
    rw [← Nat.cast_sum,h,Nat.cast_add,Nat.cast_one] at r
    exact r
  exact formula_of_empty ((congrArg (fun w => genericDim w (d+1)) y).trans (z _ u a))
end

section
/-! The maximum at every degree from 500000 with a smaller input in the upper range -/
variable {S T : ℕ}

open EPI.TenTotals

theorem MixedStrip.totals_iff (s : MixedStrip .large) (l : 1581139 ≤ d) :
    Cut d ↔ EqualTest d := by
  refine ⟨EqualTest.needed,fun z => s.cut_mixed z ?_⟩
  intro q h n
  apply s.gap_mixed n (by omega) (fun _ => l)
  have t := narrow (d:=d) (by omega) (first_excluded d)
  rw [gap_total,h]
  have u : 1581139 ≤ (d:ℝ) := by exact_mod_cast l
  norm_num [Row.rho]
  linarith only [t,u]

theorem example_maximum (s : MixedStrip .large) :
    IsGreatest {S | Possible 7182714 S} 22713735 := by
  have v : ¬10 ∣ answer 7182714+1 := by rw [sample.1];omega
  have y := (s.totals_iff (d:=7182714) (by decide)).mpr (EqualTest.of_mixed v)
  rw [← sample.1]
  exact y.maximum

variable [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K}
    {w : Ten → Geometric K × Geometric K} {F B : Bin (Geometric K)}
    {b : Fin 2 → Geometric K} {Zg : FastContacts.Family e w F}
variable {u : LocalModel e w F B b Zg}

theorem FixedRanks.totals_iff (r : FixedRanks u) (s : MixedStrip .large)
    (l : 500000 ≤ d) : Cut d ↔ EqualTest d := by
  refine ⟨EqualTest.needed,fun z => s.cut_mixed z ?_⟩
  intro q h n
  apply r.mixed s n l
  rw [gap_total,h]
  linarith only [narrow l (first_excluded d)]

theorem absolute_totals (r : FixedRanks u) (c : CapRanks u .large)
    (h : EPI.Ten.Nagata.StripUpper) (l : 500000 ≤ d) : Cut d :=
  (r.totals_iff c.strip l).mpr (EqualTest.of_strip h d)

theorem maximum_total (r : FixedRanks u) (c : CapRanks u .large)
    (h : EPI.Ten.Nagata.StripUpper) (l : 500000 ≤ d) (g : EPI.Ten.VeryGeneral v) :
    IsGreatest {S | GeometricTotal v d S} (answer d) ∧
    IsGreatest {S | 0 < EPI.TenTotals.index d S} (answer d) ∧
    Effective v (planeData (EPI.TenTotals.list (answer d)) d) :=
  (absolute_totals r c h l).geometric g
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
