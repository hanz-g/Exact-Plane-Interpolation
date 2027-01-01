import EPIPaperICommonTwoFamilies

/-! A family strictly outside the old cap and its exact last angular transfer -/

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
/-! At the endpoint of the mean bound and outside the proportional strip -/
variable {S T : ℕ}

open EPI.TenTotals
variable {t : ℕ}

def atThreshold (t : ℕ) : TenOrders := move 5000000 374 22 3 t

theorem threshold_mixed (t : ℕ) : Varied (atThreshold t) := by
  refine ⟨0,1,?_⟩
  change (500000+374:ℕ) ≠ 500000-374
  decide

theorem threshold_values (l : t ≤ 500000) :
    (∑ i,atThreshold t i) = 5000000 ∧
    BiranII.jetLength (atThreshold t)+1 = tri (1581139+1)+t^2 := by
  obtain ⟨v,w⟩ := move_total (S:=5000000) (i:=374) (j:=22) (k:=3) (l:=t)
    (by decide) (by decide) (by decide) (by exact l)
  rw [move_cost] at w
  have e : TenTotals.index 1581139 5000000 = 140370 := by rw [fastIndex_eq];decide +kernel
  rw [TenTotals.index] at e
  exact ⟨v,by unfold atThreshold;omega⟩

theorem threshold_shortfall :
    0.16991 < shortfall 1581139 5000000 ∧ shortfall 1581139 5000000 < 0.16992 := by
  rw [shortfall,lt_sub_comm,sub_lt_comm,div_lt_iff₀ root_pos,lt_div_iff₀ root_pos]
  norm_num
  constructor <;> linarith only [root_bounds.1,root_bounds.2]

theorem threshold_data (l : t ≤ 500000) :
    Effective.Ten.mean (signed (atThreshold t)) = 500000 ∧
    Effective.Ten.norm (signed (atThreshold t))^2 = 2500000280738+2*(t:ℝ)^2 := by
  obtain ⟨v,w⟩ := threshold_values l
  constructor
  · rw [(actual_scale _).2.1,average,← Nat.cast_sum,v]
    norm_num
  have a := congrArg (fun n : ℕ => (n:ℝ)) w
  have e := actual_cost (atThreshold t) 1581139
  rw [← Nat.cast_sum,v,Nat.cast_ofNat,Nat.cast_ofNat] at e
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at a
  rw [(actual_scale _).1]
  linarith only [a,e]
end

section
/-! The precise last transfer in the new cap and exclusion from the old cap -/
variable {S T : ℕ}

variable {t : ℕ}

theorem threshold_dot (l : t ≤ 500000) (c : ℝ) (u : 0 ≤ c) :
    Effective.Ten.norm (signed (atThreshold t))*c ≤
      Effective.Ten.projection (signed (atThreshold t)) ↔
      (2500000280738+2*(t:ℝ)^2)*c^2 ≤ 2500000000000 := by
  obtain ⟨m,n⟩ := threshold_data l
  rw [Effective.Ten.projection,m,← sq_le_sq₀
    (mul_nonneg (show 0 ≤ Effective.Ten.norm (signed (atThreshold t)) from Real.sqrt_nonneg _) u)
    (mul_nonneg root_pos.le (by norm_num : (0:ℝ) ≤ 500000)),
    mul_pow,mul_pow,EPI.Tail.square,n]
  norm_num

theorem threshold_angle (l : t ≤ 500000) {ρ : ℝ} (p : 0 ≤ ρ) (c : 0 ≤ 1-ρ^2/2) :
    angle (atThreshold t) ≤ ρ ↔
      (2500000280738+2*(t:ℝ)^2)*(1-ρ^2/2)^2 ≤ 2500000000000 := by
  have h : 0 < Effective.Ten.norm (signed (atThreshold t)) := by
    refine lt_of_lt_of_le ?_ (Effective.Ten.norm_ge _)
    rw [Effective.Ten.projection,(threshold_data l).1]
    exact mul_pos root_pos (by norm_num)
  have y : 0 ≤ Effective.Ten.theta (signed (atThreshold t)) := Real.sqrt_nonneg _
  rw [← (actual_scale _).2.2,← threshold_dot l _ c,← sq_le_sq₀ y p,
    ← mul_le_mul_iff_right₀ (sq_pos_of_pos h),Effective.Ten.distance h,Effective.Ten.projection]
  constructor
  · intro e
    apply (mul_le_mul_iff_right₀ h).mp
    linarith only [e]
  intro e
  linarith only [mul_le_mul_of_nonneg_left e h.le]

theorem threshold_old (l : t ≤ 500000) : 0.0003 < angle (atThreshold t) := by
  rw [← not_le,threshold_angle l (by norm_num) (by norm_num)]
  linarith only [sq_nonneg (t:ℝ)]

theorem threshold_new (l : t ≤ 500000) :
    angle (atThreshold t) ≤ 0.000425 ↔ t ≤ 292 := by
  rw [threshold_angle l (by norm_num) (by norm_num)]
  constructor
  · intro h
    by_contra! y
    have z : (293:ℝ) ≤ t := by exact_mod_cast y
    linarith only [h,pow_le_pow_left₀ (by norm_num) z 2]
  intro h
  have z : (t:ℝ) ≤ 292 := by exact_mod_cast h
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) z 2]

theorem threshold_cap (h : t ≤ 292) : InCap .large (atThreshold t) := by
  have l : t ≤ 500000 := by omega
  refine in_cap_of_angle ((threshold_values l).1.ge) ((threshold_dot l _ (by norm_num
    [Row.cosine,Row.rho])).mpr ?_)
  exact (threshold_angle l (by norm_num : (0:ℝ) ≤ 0.000425) (by norm_num)).mp
    ((threshold_new l).mpr h)
end

section
/-! The endpoint needs neither the homogeneous theorem nor the fixed strip -/
variable {S T : ℕ}

variable {t : ℕ}

theorem threshold_maximum (s : MixedStrip .large) (g : EPI.Ten.VeryGeneral v) :
    IsGreatest {S | GeometricTotal v 1581139 S} 5000000 := by
  have h : EPI.TenTotals.answer 1581139 = 5000000 := by decide +kernel
  have p : ¬10 ∣ EPI.TenTotals.answer 1581139+1 := by rw [h];omega
  have k := (s.totals_iff (d:=1581139) le_rfl).mpr (EqualTest.of_mixed p)
  rw [← h]
  exact (k.geometric g).1

theorem threshold_exact (s : MixedStrip .large) (l : t ≤ 292) :
    Formula (atThreshold t) 1581139 :=
  s.all_degrees (threshold_cap l) (threshold_mixed t) _

theorem threshold_sections (s : MixedStrip .large) (g : EPI.Ten.VeryGeneral v)
    (l : t ≤ 292) : EPI.Ten.Sections (atThreshold t) v 1581139 (1-t^2) := by
  have e := (threshold_values (t:=t) (by omega)).2
  exact g.sections ((g.minimum _ _).trans ((threshold_exact s l).1.trans (by omega)))

theorem threshold_square (s : MixedStrip .large) (g : EPI.Ten.VeryGeneral v) :
    Function.Bijective (atSites (atThreshold 1) v (1581139+1)) := by
  have y := (threshold_values (t:=1) (by decide)).2
  exact bijective_of_square ((g.minimum _ _).trans (threshold_exact s (by decide)).1) (by omega)
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
