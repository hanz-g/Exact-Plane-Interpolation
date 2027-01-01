import EPIPaperIActualOriginalUniformRankParameters
import EPIEllipticSlowInterval
import EPIEllipticMixedProfiles
import EPI.IncidenceGlobal

/-! The actual finite §12 choice retains the SAME certified Data and speed
as its slow Clean test and its fast/slow residual budgets. No cone-eventual
Ready assumption or new numerical test. -/
namespace EPI.Incidence.Coble.ActualTail
noncomputable section
set_option autoImplicit false
open Finset EPI.Incidence.Marked
open TwoWeights SmoothingWithArcs
open EPI.Elliptic EPI.Mixed

theorem actual_uniform_choice_clean {d m : ℤ}
    (s : EPI.Tail.Strip d m) (h : 60000 ≤ m) :
    ∃ a b z, EPI.Tail.Data d m a b ∧ EPI.Tail.Proposal d m a b z ∧
      EPI.Tail.Span d m b ∧ EPI.Period.Clean EPI.Incidence.Marked.w d m b := by
  rcases lt_or_ge m 200000 with v|v
  · obtain ⟨a,b,c⟩ := EPI.Tail.short_choice d v (EPI.Tail.center d m)
    have p : EPI.Tail.Data d m a b := ⟨s,h,c⟩
    obtain ⟨z,hz⟩ := p.proposal
    exact ⟨a,b,z,p,hz,p.span,EPI.Incidence.Marked.place.short (p.short_span v)⟩
  obtain ⟨a,b,a',b',i,j,c⟩ := EPI.Tail.long_choice d v (EPI.Tail.center d m)
  have p : EPI.Tail.Data d m a b := ⟨s,h,i⟩
  have q : EPI.Tail.Data d m a' b' := ⟨s,h,j⟩
  have lo : 2 ≤ |b-b'| := by rw [abs_eq_max_neg]; omega
  have hi : |b-b'| ≤ 37 := by rw [abs_eq_max_neg]; omega
  rcases EPI.Incidence.Marked.place.pair p.span q.span lo hi with k|k
  · obtain ⟨z,hz⟩ := p.proposal
    exact ⟨a,b,z,p,hz,p.span,k⟩
  obtain ⟨z,hz⟩ := q.proposal
  exact ⟨a',b',z,q,hz,q.span,k⟩

theorem actual_uniform_slow_cap {d m a b : ℤ} (p : EPI.Tail.Data d m a b) :
    (b:ℝ) ≤ 0.095*m := by
  have h := (p.intervals (n:=b) (Or.inr rfl)).2.1
  have hm : (60000:ℝ) ≤ m := by exact_mod_cast p.large
  linarith only [h,hm]

theorem actual_finite_slow_range {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
    (r : SlowData D P z) (c : (P.b:ℝ) ≤ 0.095*m) :
    RangeData D m P.a P.b.toNat z ∧
    (P.b.toNat:ℤ)-P.a-(EPI.Mixed.numbers D).x-
      EPI.Elliptic.loss P.a (EPI.Mixed.numbers D).x P.b.toNat z =
      pair (EPI.Mixed.residual D P) Cusp.slow - slowNeed D P z := by
  obtain ⟨_,d,k⟩ := r.counts
  have b := r.contact.right
  rw [show P.b.toNat-1+1 = P.b.toNat by omega] at k
  have y : (P.b.toNat:ℤ) = P.b := by omega
  have e : (P.b.toNat:ℝ) = P.b := by exact_mod_cast y
  have f : (EPI.Mixed.numbers D).x = -pair D Cusp.slow := rfl
  refine ⟨⟨e.trans_le c,by linarith [r.contact.lower],r.contact.upper.le,?_,?_,?_⟩,?_⟩
  · rw [e]
    linarith [r.contact.gap]
  · rw [f,k]
    exact r.loss.1
  · rw [f,k,y,← d]
    exact sub_nonneg.mp r.top.1
  rw [f,k,y,d]

theorem actual_uniform_selected_rank_input {d m : ℤ}
    (s : EPI.Tail.Strip d m) (h : 60000 ≤ m) :
    ∃ a b z, EPI.Tail.Proposal d m a b z ∧ EPI.Tail.Span d m b ∧
      EPI.Period.Clean EPI.Incidence.Marked.w d m b ∧
      let D : Div := (d,fun _ => m)
      let P : Powers := ⟨a,b⟩
      0 ≤ (EPI.Mixed.numbers D).x ∧ SlowData D P z ∧ FastData D P z ∧
      RangeData D (m:ℝ) a b.toNat z ∧
      (b.toNat:ℤ)-a-(EPI.Mixed.numbers D).x-
        EPI.Elliptic.loss a (EPI.Mixed.numbers D).x b.toNat z =
        pair (EPI.Mixed.residual D P) Cusp.slow - slowNeed D P z := by
  obtain ⟨a,b,z,p,hz,hs,hc⟩ := actual_uniform_choice_clean s h
  obtain ⟨g,f⟩ := actual_uniform_rank_parameters hz
  have hx : 0 ≤ (EPI.Mixed.numbers ((d,fun _ => m):Div)).x := by
    change 0 ≤ -pair ((d,fun _ => m):Div) Cusp.slow
    rw [actual_tail_equal_slow_pair,neg_neg]
    exact s.x_nonneg
  have cap : (((⟨a,b⟩ : Powers).b):ℝ) ≤ 0.095*m := actual_uniform_slow_cap p
  obtain ⟨hb,he⟩ := actual_finite_slow_range g cap
  exact ⟨a,b,z,hz,hs,hc,hx,g,f,hb,he⟩

end
end EPI.Incidence.Coble.ActualTail
