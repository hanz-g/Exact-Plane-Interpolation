import EPIPaperICommonCapGapFormula

/-! Nagata and the example at three totals without equal-order interpolation -/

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
/-! The homogeneous Nagata inequality needs only the mixed strip -/
theorem center_mem (j : Row) : RealCap j equalUnit := by
  have a := root_pos
  change RealCap j (fun _ => 1/EPI.Tail.r)
  refine ⟨fun _ => by dsimp; positivity,?_,?_⟩
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
      EPI.Tail.square]
    norm_num
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),sum_const_zero]
  exact sq_nonneg _

theorem MixedStrip.center (s : MixedStrip j) (p : 0 < genericDim q (d+1)) :
    (∑ i,(q i:ℝ)) ≤ (d:ℝ)*EPI.Tail.r := by
  obtain ⟨v,g⟩ := EPI.Ten.very_general ℝ
  have a := s.positive g (center_mem j) q d (by rwa [g.minimum])
  change ∑ i, (1/EPI.Tail.r)*(q i:ℝ) ≤ d at a
  rw [← mul_sum,one_div,← div_eq_inv_mul] at a
  exact (div_le_iff₀ root_pos).mp a

theorem MixedStrip.nagata (s : MixedStrip j) : EPI.Ten.Nagata.Cofinal := by
  refine EPI.Ten.Nagata.cofinal_iff.mpr (fun q d k => ?_)
  by_contra! t
  have u := pow_le_pow_left₀ (by positivity) (s.center (Nat.pos_of_ne_zero t)) 2
  rw [mul_pow,EPI.Tail.square,mul_comm] at u
  exact k.not_ge (by exact_mod_cast u)

theorem MixedStrip.gap_nonneg (s : MixedStrip j) (p : 0 < genericDim q (d+1)) :
    0 ≤ gap q d :=
  sub_nonneg.mpr ((div_le_iff₀ root_pos).mpr (s.center p))
end

section
/-! The entire three-total illustration is independent of the equal-order interpolation theorem -/
theorem third_total_mixed (s : MixedStrip .large) (a : 22713734 ≤ ∑ i,q i) :
    GapConclusion.{u} q 7182714 := by
  apply Formula.conclusion
  rcases Nat.eq_zero_or_pos (genericDim q (7182714+1)) with e|e
  · exact formula_of_empty e
  have b := mul_le_mul_of_nonneg_left root_bounds.2.le (by norm_num : (0:ℝ)≤7182714)
  have c := s.center e
  rw [Nat.cast_ofNat] at c
  have t : ∑ i,q i < 22713737 := by
    have k : ∑ i,(q i:ℝ) < 22713737 := by linarith only [b,c]
    exact_mod_cast k
  have n : Varied q := by
    by_contra h
    have g (i : Ten) : q i = q 0 := Classical.byContradiction (fun y => h ⟨i,0,y⟩)
    have x : (∑ i,q i) = 10*q 0 := by
      rw [sum_congr (s₂:=univ) rfl (fun i _ => g i)]
      simp
    omega
  have y : 22713734 ≤ Effective.Ten.total (signed q) := by
    unfold Effective.Ten.total signed
    exact_mod_cast a
  refine s.gap_mixed n (by norm_num) (by norm_num) ?_
  rw [← signed_gap]
  have u := (Effective.Ten.least_total _).mpr y
  norm_num [Row.rho] at u ⊢
  exact u
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
