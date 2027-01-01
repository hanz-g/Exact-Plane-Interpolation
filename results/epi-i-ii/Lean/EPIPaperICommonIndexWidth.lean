import EPIPaperICommonTopSpectrum

/-! Extra additive width under nonnegative index and attainment at the maximum -/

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
/-! Nonnegative expected index allows a further additive width in the gap -/
variable {S T : ℕ}

theorem extra_sum (l : 1581139 ≤ d) (b : shortfall d S ≤ 0.0000000903125*d+0.0811375) :
    3.16227766016*((d:ℝ)-0.0000000903125*d-0.0811375) ≤ S ∧ 5000000 ≤ S := by
  have w : (1581139:ℝ) ≤ d := by exact_mod_cast l
  rw [shortfall,sub_le_comm,le_div_iff₀ root_pos] at b
  have e : 0 ≤ (d:ℝ)-0.0000000903125*d-0.0811375 := by linarith only [w]
  have p : 3.16227766016*((d:ℝ)-0.0000000903125*d-0.0811375) ≤ S := by
    linarith only [b,mul_le_mul_of_nonneg_right root_bounds.1.le e]
  exact ⟨p,by exact_mod_cast (show (4999999:ℝ) < S by linarith only [p,w])⟩

theorem actual_cost (q : TenOrders) (d : ℕ) :
    2*(tri (d+1):ℝ)-2*(BiranII.jetLength q:ℝ) =
      (d:ℝ)^2+3*d+2-radius (realOrders q)^2-∑ i,(q i:ℝ) := by
  have t : (2:ℝ)*tri (d+1) = ((d:ℝ)+1)*(d+1+1) := by exact_mod_cast tri_double (d+1)
  rw [t,cost_order]
  ring

theorem radius_le_extra (l : 1581139 ≤ d)
    (b : gap q d ≤ 0.0000000903125*d+0.0811375) (p : BiranII.jetLength q ≤ tri (d+1)) :
    radius (realOrders q) ≤ (d:ℝ)-0.0811377 := by
  have w : (1581139:ℝ) ≤ d := by exact_mod_cast l
  rw [gap_total] at b
  have m := (extra_sum l b).1
  rw [Nat.cast_sum] at m
  have y : (BiranII.jetLength q:ℝ) ≤ tri (d+1) := by exact_mod_cast p
  apply le_of_sq_le_sq _ (by linarith only [w])
  linarith only [m,w,y,actual_cost q d]
end

section
/-! An all-distribution conclusion restricted only by nonnegativity of the expected index -/
variable {S T : ℕ}

theorem in_cap_of_angle (t : 5000000 ≤ ∑ i,q i)
    (a : Effective.Ten.norm (signed q)*Row.large.cosine ≤
      Effective.Ten.projection (signed q)) : InCap .large q := by
  have m : 500000 ≤ Effective.Ten.mean (signed q) := by
    rw [(actual_scale q).2.1,average,← Nat.cast_sum]
    linarith only [show (5000000:ℝ) ≤ ∑ i,q i by exact_mod_cast t]
  have p : 0 < Effective.Ten.mean (signed q) := by linarith only [m]
  have r := (mul_pos root_pos p).trans_le (Effective.Ten.norm_ge (signed q))
  have v : Effective.Cone .large (Effective.Ten.mean (signed q))
      (Effective.Ten.norm (signed q)) := ⟨p,r,a,fun _ => m⟩
  have h := Effective.Ten.signs v
  refine ⟨fun i => ?_,?_,fun _ => Or.inl ?_⟩
  · exact_mod_cast (show (0:ℤ) < q i from h i)
  · rw [← (actual_scale q).2.2]
    exact (Effective.Ten.angular h).mpr a
  rwa [← (actual_scale q).2.1]

theorem extra_in_cap (l : 1581139 ≤ d)
    (b : gap q d ≤ 0.0000000903125*d+0.0811375) (p : BiranII.jetLength q ≤ tri (d+1)) :
    InCap .large q := by
  have r := radius_le_extra l b p
  apply in_cap_of_angle (extra_sum l (by rwa [← gap_total])).2
  rw [← signed_gap,Effective.Ten.gap,Effective.Ten.projected] at b
  rw [(actual_scale q).1,Row.cosine,Row.rho]
  linarith only [r,b]

theorem extra_gap (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper)
    (l : 1581139 ≤ d) (b : gap q d ≤ 0.0000000903125*d+0.0811375)
    (p : 0 ≤ euler (planeData q d)) : GapConclusion.{u} q d := by
  rw [← plane_index] at p
  exact (s.complete (EPI.Ten.Nagata.strip_iff_all.mp h) (extra_in_cap l b (by omega)) d).conclusion
end

section
/-! All dimensions through the balanced index are already attained from degree 3501500 -/
variable {S T : ℕ}

open EPI.TenTotals

theorem maximum_extra (l : 3501500 ≤ d) :
    shortfall d (answer d) ≤ 0.0000000903125*d+0.0811375 := by
  have a : (3501500:ℝ) ≤ d := by exact_mod_cast l
  have e : errorTerm d < 0.000000036 := by
    rw [errorTerm,div_lt_iff₀ (by positivity)]
    linarith only [a]
  have u : 1/EPI.Tail.r < 0.316227767 := (div_lt_iff₀ root_pos).mpr
    (by linarith only [root_bounds.1])
  have w := at_maximum d
  unfold drift at w
  linarith only [w,e,u,a,root_bounds.2]

theorem extra_onto (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper)
    (l : 1581139 ≤ d) (b : shortfall d S ≤ 0.0000000903125*d+0.0811375)
    (z : 0 ≤ EPI.TenTotals.index d S) {t : ℕ} (p : t ≤ EPI.TenTotals.count d S) :
    ∃ q : TenOrders, (∑ i,q i) = S ∧ BiranII.jetLength q+t = tri (d+1) ∧
      ∀ {K : Type u} [Field K] {v : Ten → K × K}, EPI.Ten.VeryGeneral v →
        EPI.Ten.Sections q v d t ∧ Function.Surjective (atSites q v (d+1)) ∧
        (t = 0 → Function.Bijective (atSites q v (d+1))) := by
  have a : (1581139:ℝ) ≤ d := by exact_mod_cast l
  have u := lots_of_orders (S:=S) (d:=d) (by linarith only [b,a])
  obtain ⟨q,k,y,f⟩ := dimension_list (count_le (by omega) u) p
  have m : BiranII.jetLength q+t = tri (d+1) := by
    rw [EPI.TenTotals.index] at z
    rw [TenTotals.count] at p y
    omega
  have w := extra_in_cap (q:=q) l (by rwa [gap_total,k]) (by omega)
  have e := s.complete (EPI.Ten.Nagata.strip_iff_all.mp h) w d
  refine ⟨q,k,m,?_⟩
  intro L _ v g
  have a : planeExact q v (d+1) := (g.minimum _ _).trans e.1
  exact ⟨g.sections (a.trans f),space_onto q v _ (by omega) a,
    fun n => bijective_of_square a (by omega)⟩

theorem top_attainment (s : MixedStrip .large) (h : EPI.Ten.Nagata.StripUpper)
    (l : 3501500 ≤ d) {t : ℕ} (p : t ≤ EPI.TenTotals.count d (answer d)) :
    ∃ q : TenOrders, (∑ i,q i) = answer d ∧ BiranII.jetLength q+t = tri (d+1) ∧
      ∀ {K : Type u} [Field K] {v : Ten → K × K}, EPI.Ten.VeryGeneral v →
        EPI.Ten.Sections q v d t ∧ Function.Surjective (atSites q v (d+1)) ∧
        (t = 0 → Function.Bijective (atSites q v (d+1))) :=
  extra_onto s h (by omega) (maximum_extra l) (TenTotals.positive d).le p
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
