import EPIPaperICommonTwinLosses
import EPIPaperICommonFiniteMarkTwoMillion

/-! One selected pair avoids both actual resonances and meets all the integral contact bounds. -/

namespace EPI.Mixed.Effective.Twin
noncomputable section
set_option autoImplicit false
open EPI.Tail Finset
variable {g : Strip} {x y : Site} {i l : ℤ} {r : Bool} {f χ H W z : ℝ} {P : Powers}


section
/-! Choose the two period tests on the actual original cubic, before the speed is requested. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Elliptic.FiniteMark FirstNormalNativeConductor
open EPI.Incidence.Coble.TwoWeights.Applications
variable {D : Coble.Div} {z₀ : ℚ}

theorem Range.open_hit (h : Range g) (o : Oriented D.2) :
    ∃ (r : Bool) (i : ℤ), Hit r g i ∧
      Two D actualOriginalFiniteMarkLabel (orders r g (numbers D) i).b := by
  obtain ⟨i,p⟩ := h.hit false
  obtain ⟨l,u⟩ := h.hit true
  have b : Moved D actualOriginalFiniteMarkLabel := o.2 D.1
  have q : Two D actualOriginalFiniteMarkLabel (orders false g (numbers D) i).b ∨
      Two D actualOriginalFiniteMarkLabel (orders true g (numbers D) l).b := by
    rcases h.separate p u (numbers D) with k|k
    · exact b.either k
    exact (b.either k).symm
  exact q.elim (fun v => ⟨false,i,p,v⟩) (fun v => ⟨true,l,u,v⟩)

theorem Range.actual (h : Range (capStrip D)) (o : Oriented D.2) :
    ∃ (P : Powers) (x : Site) (f : ℝ),
      Two D actualOriginalFiniteMarkLabel P.b ∧
      x.M=Ten.mean D.2 ∧ x.d=D.1 ∧ x.t=Ten.deviation D.2 0 ∧
      ∀ N : ℕ, ∃ z : ℚ, N < z.den ∧ Realized (numbers D) P x f z := by
  obtain ⟨r,i,t,y⟩ := h.open_hit (D:=D) o
  exact ⟨_,_,_,y,rfl,rfl,rfl,h.select (represents D) t⟩

theorem Realized.old (a : Realized (numbers D) P x f z₀) : 5 ≤ (numbers D).x := by
  have b := a.speed.box
  obtain ⟨e,u⟩ := b.degree
  rw [← sub_le_iff_le_add',le_div_iff₀ (by norm_num : (0:ℝ)<2*3.16227766016)] at u
  have t : 5 ≤ x.old := by
    rw [Site.old]
    linarith only [b.scale,b.mark.2,u]
  rw [a.exact.rest] at t
  exact_mod_cast t

theorem Realized.window (a : Realized (numbers D) P x f z₀) :
    EPI.Mixed.Window D P z₀ := by
  obtain ⟨u,v,w,_⟩ := a.speed.zone
  have t := a.speed.loss
  rw [EPI.Mixed.Window,slack,a.exact.ratio,a.exact.delta]
  refine ⟨a.speed.box.ratio.1.le,?_,v.le,w.le,?_,?_⟩
  · change 0 < x.sigma z₀
    linarith only [u]
  · linarith only [t.1]
  linarith only [t.2]
end

section
/-! The selected height and marking meet the period test and both exact Taylor bounds simultaneously. -/
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Elliptic.FiniteMark FirstNormalNativeConductor
open EPI.Incidence.Coble.TwoWeights.Applications
variable {D : Coble.Div} {z₀ : ℚ}
open FastCurve Cusp TwoWeights SmoothingWithArcs
universe u

theorem Realized.needs (a : Realized (numbers D) P x f z₀) :
    (0 < fastNeed D P z₀ ∧ fastNeed D P z₀ < P.a) ∧
    (0 < slowNeed D P z₀ ∧ slowNeed D P z₀ < pair (Mixed.residual D P) slow) := by
  have s := a.shares
  rw [(cap_losses _ _ _).1,(cap_losses _ _ _).2,← (cap_pairs a.contact a.exact).2.1] at s
  exact ⟨⟨s.1,s.2.1⟩,s.2.2.1,by exact_mod_cast s.2.2.2⟩

theorem Realized.contacts (a : Realized (numbers D) P x f z₀) :
    P.a+3 < pair (Mixed.residual D P) fast ∧ 2*pair (Mixed.residual D P) slow < P.b := by
  have b := a.speed.box
  have p : x.a+3 < x.tf := by linarith only [b.size.relative.1,b.size.top,b.room.1]
  have q : 2*x.ts < x.b := by
    rw [Site.ts]
    linarith only [b.residue.1,b.size.relative.2.1,b.room.1]
  obtain ⟨u,v,_⟩ := cap_pairs a.contact a.exact
  rw [a.exact.fast,← u] at p
  rw [a.exact.slow,← v] at q
  exact ⟨by exact_mod_cast p,by exact_mod_cast q⟩

theorem Realized.avoid (a : Realized (numbers D) P x f z₀) :
    6*P.b < Kdot D+11*(-pair D slow) := by
  have h := a.speed.box
  have p := h.size.avoid
  rw [a.exact.kd,a.exact.rest,a.exact.slow] at p
  have u : 6*(P.b:ℝ) < (numbers D).k+11*((numbers D).x:ℝ) := by
    linarith only [h.scale,p]
  exact_mod_cast u

theorem Realized.joint (a : Realized (numbers D) P x f z₀) (v : CapOrder D.2) :
    Joint.{u} D P z₀ := by
  have m := a.contact
  have k := a.avoid
  have p := a.contacts.2
  obtain ⟨e,b⟩ := a.needs.2
  refine ⟨⟨m.right,by linarith only [m.lower],m.upper,by linarith only [m.gap],
      e,b,p,?_,fun n h => by omega⟩,⟨m,⟨e.le,by omega⟩,by omega,by omega⟩,
      ?_,?_,tested a.contact a.even a.window Slots.positions⟩
  · have y := v.1
    simp [EPI.Elliptic.oldClass,canonical]
    exact y
  · unfold longPhase
    omega
  have l : (EPI.Elliptic.oldClass D).2 ∘ Slots.positions =
      fun i => D.2 (Slots.positions i) - 2 * Kdot D := by
    ext i
    simp [EPI.Elliptic.oldClass,canonical,sub_eq_add_neg]
  unfold longPhase
  rw [l]
  have t := v.2 (2*Kdot D)
  omega

theorem Range.certificate (h : Range (capStrip D)) (o : Oriented D.2) :
    ∃ (P : Powers) (x : Site) (f : ℝ),
      Two D actualOriginalFiniteMarkLabel P.b ∧ 5 ≤ (numbers D).x ∧
      x.M=Ten.mean D.2 ∧ x.d=D.1 ∧ x.t=Ten.deviation D.2 0 ∧
      ∀ N : ℕ, ∃ z : ℚ, N < z.den ∧ Realized (numbers D) P x f z ∧ Joint.{u} D P z := by
  obtain ⟨P,x,f,k,b,t,u,w⟩ := h.actual o
  obtain ⟨_,_,a⟩ := w 0
  refine ⟨P,x,f,k,a.old,b,t,u,fun N => ?_⟩
  obtain ⟨z,d,e⟩ := w N
  exact ⟨z,d,e,e.joint o.1⟩
end

end
end EPI.Mixed.Effective.Twin
