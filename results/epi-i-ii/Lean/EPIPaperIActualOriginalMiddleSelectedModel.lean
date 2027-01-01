import EPI.PeriodSelected
import EPI.IncidenceGlobal
import EPIPaperIActualOriginalUniformRankParameters

/-! Retain the elementary tests on the SAME certified finite row of I
§12.2. The already proved middle table is unpacked, not evaluated
again. The normalized rank witness and the actual p-adic Clean use
the same preserved row and both tests, including rows outside Window. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset EPI.Incidence.Marked
open TwoWeights SmoothingWithArcs
open EPI.Mixed
open EPI.Tail.Middle EPI.Tail.Middle.One

theorem actual_middle_witness_elementary (d m : ℕ)
    (h : 8184 ≤ m) (h' : m < 60000) (s : EPI.Tail.Strip d m) :
    ∃ r : Row, ∃ L : Fin 3 → ℕ → ℤ, r.d=d ∧ r.m=m ∧
      Witness r L ∧ residualTests r.d r.m r.a r.b := by
  obtain ⟨_,rs,c,_,_,_,_,f⟩ := large_table
  obtain ⟨r,w,hm,hd⟩ := c.covers d m h h' s
  have v : r.skip = false := by
    by_contra! k
    have q := Row.skipped (c.checked r w).2.2 (Bool.eq_true_of_ne_false k)
    omega
  have p := c.checked r w
  have t := Row.base p.2.2 v
  obtain ⟨L,l⟩ := witness p.2.2 v (f r w v)
  exact ⟨r,L,hd,hm,l,of_decide_eq_true (Bool.and_eq_true_iff.mp t).2⟩

theorem actual_parameters_slow_data {d m a b : ℤ} {z : ℚ}
    (p : EPI.Tail.Parameters d m a b z) :
    SlowData ((d,fun _ => m):Div) ⟨a,b⟩ z := by
  have c := actual_uniform_contact p
  have hR := actual_uniform_residual_eq d m c
  have hS := actual_uniform_slow_need d m a b z
  refine ⟨c,?_,?_⟩
  · rw [hS]
    exact ⟨by have := p.tests.slowDef.1; omega,p.tests.slowDef.2⟩
  · rw [hR,actual_tail_residual_slow_pair,hS]
    exact ⟨by have := p.tests.remaining.1; omega,p.tests.remaining.2⟩

theorem actual_parameters_fast_bounds {d m a b : ℤ} {z : ℚ}
    (p : EPI.Tail.Parameters d m a b z) :
    let D : Div := (d,fun _ => m)
    let P : Powers := ⟨a,b⟩
    0 ≤ fastNeed D P z ∧ fastNeed D P z ≤ a ∧
    a+3 ≤ pair (EPI.Mixed.residual D P) Cusp.fast ∧ Slots.placed D.2 := by
  dsimp only
  have c := actual_uniform_contact p
  have hR := actual_uniform_residual_eq d m c
  rw [actual_uniform_fast_need,hR,actual_tail_residual_fast_pair]
  exact ⟨p.tests.fastDef.1,p.tests.fastDef.2,p.tests.fastDeg,actual_uniform_mark_slots m⟩

open EPI.Moment.Rotation in
theorem actual_middle_selected_model (d m : ℕ)
    (h : 8184 ≤ m) (h' : m < 60000) (s : EPI.Tail.Strip d m) :
    ∃ u : Model d m, u.Ranks ∧ residualTests d m u.a u.b ∧
      EPI.Tail.ShortSpan d m u.b ∧ EPI.Period.Clean EPI.Incidence.Marked.w d m u.b ∧
      SlowData (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨u.a,u.b⟩ u.z := by
  obtain ⟨r,L,rfl,rfl,w,p⟩ := actual_middle_witness_elementary d m h h' s
  let u := Finite.model w
  exact ⟨u,u.ranks,p,w.span,EPI.Incidence.Marked.place.short w.span,
    actual_parameters_slow_data u.parameters⟩

end
end EPI.Incidence.Coble.ActualTail
