import EPIPaperICommonVarianceCriterion
import EPIPaperICommonPellOrders

/-! Reflection of the deviations and an angle bound uniform over all distributions -/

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
/-! Reflection of deviations and preservation of variance on the actual ten entries -/
variable {S T : ℕ}

open EPI.TenTotals

theorem average_total (q : TenOrders) : average q = (totalQ q:ℝ)/10 := by
  rw [average,totalQ,Nat.cast_sum]

theorem reflected_entry (q : TenOrders) (d : ℕ) (i : Ten) :
    (liftQ d q i:ℝ)-average (liftQ d q) = -((q i:ℝ)-average q) := by
  rw [average_total,average_total,lift_sum,nextS]
  have h : (liftQ d q i:ℝ)+q i = (shiftQ d q:ℝ) := by exact_mod_cast lift_add d q i
  rw [shiftQ] at h
  push_cast at h ⊢
  linarith only [h]

theorem lift_variance (q : TenOrders) (d : ℕ) : variance (liftQ d q) = variance q := by
  simp only [variance,reflected_entry,neg_sq]

theorem diameter (q : TenOrders) : 10*variance q ≤ 9*(totalQ q:ℝ)^2 := by
  have p : radius (realOrders q)^2 ≤ (totalQ q:ℝ)^2 := by
    rw [radius_sq,pow_two]
    nth_rw 1 [totalQ]
    rw [Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro i _
    rw [realOrders,sq]
    have y : q i ≤ totalQ q := single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast y) (Nat.cast_nonneg _)
  rw [variance_eq q 0,gap_total,shortfall,sub_sub_cancel,div_pow,EPI.Tail.square]
  change 10*(radius (realOrders q)^2 - (totalQ q:ℝ)^2/10) ≤ _
  linarith only [p]

theorem lift_varied (d : ℕ) (n : Varied q) : Varied (liftQ d q) := by
  obtain ⟨i,k,p⟩ := n
  exact ⟨i,k,fun h => p ((same_entries _ _ _ _).mp h)⟩
end

section
/-! A direct chordal estimate with the projected mean in the denominator -/
variable {S T : ℕ}

open EPI.TenTotals

theorem chord_linear {R P t : ℝ} (p : 0 < P) (l : P ≤ R)
    (a : R^2*t^2 = 2*R*(R-P)) : P^2*t^2 ≤ R^2-P^2 := by
  have r := p.trans_le l
  have u : R*t^2 = 2*(R-P) :=
    mul_left_cancel₀ r.ne' (by linarith only [a])
  have m := mul_le_mul_of_nonneg_right l (mul_nonneg p.le (sq_nonneg t))
  linarith only [m,congrArg (fun x => x*P) u,sq_nonneg (R-P)]

theorem chord_variance (p : ∀ i, 0 < q i) :
    ((totalQ q:ℝ)*angle q)^2 ≤ 10*variance q := by
  let w := signed q
  have z : ∀ i, 0 < w i := by intro i;unfold w signed;exact_mod_cast p i
  have m := mul_pos root_pos (Effective.Ten.mean_pos z)
  have e := chord_linear m (Effective.Ten.norm_ge w) (Effective.Ten.distance
    (Effective.Ten.norm_pos z))
  have y : EPI.Tail.r*Effective.Ten.mean w = (totalQ q:ℝ)/EPI.Tail.r := by
    rw [show w=signed q from rfl,(actual_scale q).2.1,average_total,eq_div_iff root_pos.ne']
    linear_combination (totalQ q/10:ℝ) * EPI.Tail.square
  rw [y,show w=signed q from rfl,(actual_scale q).1,(actual_scale q).2.2,div_pow,
    EPI.Tail.square] at e
  rw [mul_pow,variance_eq q 0,gap_total,shortfall,sub_sub_cancel,div_pow,EPI.Tail.square]
  unfold totalQ at e ⊢
  linarith only [e]

theorem angle_product {v : TenOrders} (p : ∀ i, 0 < v i) (k : variance v = variance q) :
    (totalQ v:ℝ)*angle v ≤ 3*(totalQ q:ℝ) := by
  have e := chord_variance p
  rw [k] at e
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [e,diameter q]
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
