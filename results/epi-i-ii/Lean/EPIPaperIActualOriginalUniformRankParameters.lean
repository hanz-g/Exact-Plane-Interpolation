import EPIPaperIActualOriginalUniformTailExact
import EPIMixedTwoInputs
import EPI.MiddleSpeed

/-! I §§11–12: the already verified finite Tail.Proposal gives the actual
slow and fast curve-test inputs, without the stronger cone-eventual Ready or
Prepared assumptions on residual dimensions. All classes are the original
marked divisor and both original test curves. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset EPI.Incidence.Marked
open TwoWeights SmoothingWithArcs

theorem actual_uniform_contact {d m a b : ℤ} {z : ℚ}
    (p : EPI.Tail.Parameters d m a b z) :
    EPI.Mixed.Contact (⟨a,b⟩ : EPI.Mixed.Powers) z := by
  refine ⟨?_,?_,p.den,p.range.1,p.range.2,p.interior.1,p.interior.2⟩
  · change 1 < a
    have := p.fastPow
    omega
  · change 1 < b
    have := p.slowPow
    omega

theorem actual_uniform_floor_cost {a b : ℤ} {z : ℚ}
    (h : EPI.Mixed.Contact (⟨a,b⟩ : EPI.Mixed.Powers) z) :
    floorCost z.num.toNat z.den b.toNat = EPI.Tail.floorSum b (z:ℝ) := by
  have hSpeed : (EPI.Tail.Middle.speed z.num.toNat z.den : ℝ) = (z:ℝ) := by
    rw [EPI.Tail.Middle.cast_speed]
    exact h.numerator.2
  unfold floorCost EPI.Tail.floorSum
  refine sum_congr rfl fun i _ => ?_
  rw [← hSpeed,EPI.Tail.Middle.real_floor,Nat.mul_succ]

theorem actual_tail_class_fast : actualTailClass Cusp.fast = EPI.Tail.Class.fastCurve := by
  simp [actualTailClass,Cusp.fast,Cusp.systemClass,EPI.Tail.Class.fastCurve]

theorem actual_tail_equal_fast_pair (d m : ℤ) :
    pair ((d,fun _ => m):Div) Cusp.fast = EPI.Tail.e d m := by
  have h : actualTailClass ((d,fun _ => m):Div) = EPI.Tail.Class.term d m 0 0 := by
    simpa [actualTailResidual] using actual_tail_residual_class d m 0 0
  rw [← actual_tail_class_inner,h,actual_tail_class_fast,EPI.Tail.Class.fast_intersection]
  simp [EPI.Tail.tf]

theorem actual_tail_equal_slow_pair (d m : ℤ) :
    pair ((d,fun _ => m):Div) Cusp.slow = -EPI.Tail.x d m := by
  simpa [actualTailResidual,EPI.Tail.ts] using actual_tail_residual_slow_pair d m 0 0

theorem actual_tail_residual_fast_pair (d m a b : ℤ) :
    pair (actualTailResidual d m a b) Cusp.fast = EPI.Tail.tf d m a b := by
  rw [← actual_tail_class_inner,actual_tail_residual_class,actual_tail_class_fast,
    EPI.Tail.Class.fast_intersection]

theorem actual_uniform_residual_eq (d m : ℤ) {a b : ℤ} {z : ℚ}
    (h : EPI.Mixed.Contact (⟨a,b⟩ : EPI.Mixed.Powers) z) :
    EPI.Mixed.residual ((d,fun _ => m):Div) ⟨a,b⟩ = actualTailResidual d m a b := by
  rw [h.residual_eq,actualTailResidual]
  change ((d,fun _ => m):Div) - (a • Cusp.fast + b • Cusp.slow) =
    ((d,fun _ => m):Div) - a • Cusp.fast - b • Cusp.slow
  abel

theorem actual_uniform_fast_need (d m a b : ℤ) (z : ℚ) :
    fastNeed ((d,fun _ => m):Div) ⟨a,b⟩ z =
      EPI.Tail.fast d m a (EPI.Tail.floorSum b (z:ℝ)) := by
  rw [fastNeed,fastLoss,actual_tail_equal_fast_pair,EPI.Tail.fast]

theorem actual_uniform_slow_need (d m a b : ℤ) (z : ℚ) :
    slowNeed ((d,fun _ => m):Div) ⟨a,b⟩ z =
      EPI.Tail.slow d m a b (EPI.Tail.floorSum b (z:ℝ)) := by
  rw [slowNeed,slowLoss,actual_tail_equal_slow_pair,EPI.Tail.slow]
  simp

theorem actual_uniform_mark_slots (m : ℤ) :
    EPI.Mixed.Slots.placed (fun _ : Ten => m) := by
  change ∀ c : ℤ, (4 ∣ EPI.Mixed.Slots.long (fun _ => m-c)) ∧
    (3 ∣ EPI.Mixed.Slots.short (fun _ => m-c))
  intro c
  refine ⟨⟨7*(m-c),?_⟩,⟨m-c,?_⟩⟩
  · unfold EPI.Mixed.Slots.long
    ring
  · unfold EPI.Mixed.Slots.short
    ring

theorem actual_uniform_window {d m a b : ℤ} {z : ℚ}
    (p : EPI.Tail.Window d m a b (z:ℝ)) :
    EPI.Mixed.Window ((d,fun _ => m):Div) ⟨a,b⟩ z := by
  have hN : (EPI.Mixed.numbers ((d,fun _ => m):Div)).nominal ⟨a,b⟩ (z:ℝ) =
      EPI.Tail.Δ d m a b (z:ℝ) := by
    change (pair ((d,fun _ => m):Div) Cusp.fast:ℝ) +
      (9-(z:ℝ)*(EPI.Tail.τ a b)^2)*((a:ℝ)-1)/2 = EPI.Tail.Δ d m a b (z:ℝ)
    rw [actual_tail_equal_fast_pair]
    rfl
  have hG : EPI.Mixed.slack (⟨a,b⟩ : EPI.Mixed.Powers) z = EPI.Tail.σ a b (z:ℝ) := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (2.37:ℝ) ≤ EPI.Tail.τ a b
    linarith only [p.ratio.1]
  · rw [hG]
    linarith only [p.gap.1]
  · rw [hG]
    exact p.gap.2
  · rw [hG]
    exact p.sum
  · rw [hN]
    linarith only [p.loss.1]
  · rw [hN]
    exact p.loss.2

theorem actual_uniform_rank_parameters {d m a b : ℤ} {z : ℚ}
    (p : EPI.Tail.Proposal d m a b z) :
    let D : Div := (d,fun _ => m)
    let P : EPI.Mixed.Powers := ⟨a,b⟩
    SlowData D P z ∧ FastData D P z := by
  dsimp only
  have c := actual_uniform_contact p.toParameters
  have hR := actual_uniform_residual_eq d m c
  have hS := actual_uniform_slow_need d m a b z
  have hF := actual_uniform_fast_need d m a b z
  refine ⟨⟨c,?_,?_⟩,⟨c,p.even,actual_uniform_window p.window,?_,?_,
    actual_uniform_mark_slots m⟩⟩
  · rw [hS]
    exact ⟨by have := p.tests.slowDef.1; omega,p.tests.slowDef.2⟩
  · rw [hR,actual_tail_residual_slow_pair,hS]
    exact ⟨by have := p.tests.remaining.1; omega,p.tests.remaining.2⟩
  · rw [hF]
    exact p.tests.fastDef
  · rw [hR,actual_tail_residual_fast_pair]
    exact p.tests.fastDeg

end
end EPI.Incidence.Coble.ActualTail
