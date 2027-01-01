import EPIPaperICommonAbsoluteBudget
import EPIPaperICommonCapMaximum

/-! An absolute-strip trial on the prescribed marking with both jet tests -/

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
/-! An absolute trial keeps the actual order, contacts and two strictly positive needs -/
open EPI.Mixed.Effective.Absolute
variable {a : Absolute.Zone} {x : Site} {f : ℝ}

structure FixedTrial (a : Absolute.Zone) (D : Div) (P : Powers) (z : ℚ) (x : Site) (f : ℝ) : Prop where
  even : 2 ∣ P.a
  contact : Contact P z
  window : EPI.Mixed.Window D P z
  exact : Exact x (EPI.Mixed.numbers D) P
  numeric : Speed a x f z
  physical : x.M=Effective.Ten.mean D.2 ∧ x.d=D.1 ∧ x.t=Effective.Ten.deviation D.2 0
  room : x.s-f < 1.31
  sides : a ≠ .middle → (euler D:ℝ) < -0.014*x.M
  value : (euler (Mixed.residual D P):ℝ)-euler D=f*x.ell
  fneed : 0 < fastNeed D P z ∧ fastNeed D P z < P.a
  sneed : 0 < slowNeed D P z ∧ slowNeed D P z < pair (Mixed.residual D P) slow

theorem fixed_window (h : Absolute.Selected a g (EPI.Mixed.numbers D) i z) :
    EPI.Mixed.Window D (Absolute.powers a (EPI.Mixed.numbers D) i) z := by
  obtain ⟨u,v,w,_⟩ := h.numeric.zone
  have e := h.numeric.nominal
  rw [EPI.Mixed.Window,slack,h.exact.ratio,h.exact.delta]
  refine ⟨h.numeric.box.ratio.1.le,?_,v.le,w.le,?_,?_⟩
  · change 0 < (Absolute.site a g i).sigma z
    linarith only [u]
  · linarith only [e.1]
  linarith only [e.2]

theorem fixed_trial (b : Absolute.Base a (capStrip D))
    (r : a ≠ .middle → (euler D:ℝ) < -0.014*Effective.Ten.mean D.2)
    (h : Absolute.Selected a (capStrip D) (EPI.Mixed.numbers D) i z) :
    FixedTrial a D (Absolute.powers a (EPI.Mixed.numbers D) i) z
      (Absolute.site a (capStrip D) i) (score a (capStrip D) i) := by
  have s := h.shares
  rw [(cap_losses _ _ _).1,(cap_losses _ _ _).2] at s
  refine ⟨h.even,h.contact,fixed_window h,h.exact,h.numeric,⟨rfl,rfl,rfl⟩,h.room b,r,?_,
    ⟨s.1,s.2.1⟩,s.2.2.1,?_⟩
  · rw [h.contact.residual_euler,h.value,add_sub_cancel_left]
  have m := s.2.2.2
  rw [← (cap_pairs h.contact h.exact).2.1] at m
  exact_mod_cast m
end

section
/-! The prescribed marks satisfy both tests at the original powers -/
open EPI.Mixed.Effective.Absolute
variable {a : Absolute.Zone} {x : Site} {f : ℝ}

namespace FixedTrial

theorem contacts (t : FixedTrial a D P z x f) :
    P.a+3 < pair (Mixed.residual D P) fast ∧ 2*pair (Mixed.residual D P) slow < P.b := by
  have e := t.numeric.box
  have r := e.width
  have i := e.index_bounds
  have d := e.room.1
  have h : x.a+3 < x.tf := by linarith only [r.relative.2.1,d,r.top]
  have k : 2*x.ts < x.b := by rw [Site.ts];linarith only [r.relative.2.2,d,i.1]
  obtain ⟨u,v,_⟩ := cap_pairs t.contact t.exact
  rw [t.exact.fast,← u] at h
  rw [t.exact.slow,← v] at k
  exact ⟨by exact_mod_cast h,by exact_mod_cast k⟩

theorem avoid (t : FixedTrial a D P z x f) :
    6*P.b < Kdot D+11*(-pair D slow) := by
  have p := t.numeric.box.width.avoid
  rw [t.exact.kd,t.exact.rest,t.exact.slow] at p
  have u : 6*(P.b:ℝ) < (EPI.Mixed.numbers D).k+11*((EPI.Mixed.numbers D).x:ℝ) := by
    linarith only [t.numeric.box.scale,p]
  exact_mod_cast u

theorem margin (t : FixedTrial a D P z x f) :
    pair (Mixed.residual D P) slow < euler (Mixed.residual D P)-euler D ∧
    euler (Mixed.residual D P)-euler D < pair (Mixed.residual D P) fast-1 := by
  have v := t.numeric.box
  obtain ⟨a,b,_⟩ := cap_pairs t.contact t.exact
  have h : 0 < x.ell := by linarith only [v.room.1]
  have w : x.ts < f*x.ell ∧ f*x.ell < x.tf-1 :=
    ⟨sub_pos.mp (allowance t.numeric.toLevel),
      by linarith only [mul_le_mul_of_nonneg_right t.numeric.top h.le,v.width.top,v.room.1]⟩
  rw [← a,← b,← t.value] at w
  exact_mod_cast w

theorem asymmetric (t : FixedTrial a D P z x f) (v : CapOrder D.2) : Asymmetric D P z := by
  have m := t.contact
  have k := t.avoid
  refine ⟨m.right,by linarith only [m.lower],m.upper,by linarith only [m.gap],
    t.sneed.1,t.sneed.2,t.contacts.2,?_,fun n h => by omega⟩
  have y := v.1
  simp [oldClass,canonical]
  exact y

theorem slow (t : FixedTrial a D P z x f) : SlowData D P z := by
  obtain ⟨a,b⟩ := t.sneed
  have k := t.contacts.2
  exact ⟨t.contact,⟨a.le,by omega⟩,by omega,by omega⟩

theorem joint (t : FixedTrial a D P z x f) (v : CapOrder D.2) : Joint.{u} D P z := by
  refine ⟨t.asymmetric v,t.slow,?_,?_,tested t.contact t.even t.window Slots.positions⟩
  · unfold longPhase
    omega
  have l : (oldClass D).2 ∘ Slots.positions =
      fun i => D.2 (Slots.positions i) - 2 * Kdot D := by
    ext i
    simp [oldClass,canonical,sub_eq_add_neg]
  unfold longPhase
  rw [l]
  have k := v.2 (2*Kdot D)
  omega

end FixedTrial
end

section
/-! A single permutation minimizes the asymmetric penalty and fixes both short slots -/
open EPI.Mixed.Effective.Absolute
variable {a : Absolute.Zone} {x : Site} {f : ℝ}

theorem fixed_perm {w : Ten → ℤ} {c : ℝ} (h : Effective.Ten.Fixed w c)
    (σ : Equiv.Perm Ten) : Effective.Ten.Fixed (w ∘ σ) c := by
  have p := Effective.Ten.perm w σ
  rcases h with ⟨t,l,v,k⟩
  constructor <;> simp only [Effective.Ten.mass,p.1,p.2] at k ⊢ <;> assumption

theorem fixed_order {w : Ten → ℤ} (n : ∃ i k, w i ≠ w k) :
    ∃ σ : Equiv.Perm Ten, CapOrder (w ∘ σ) ∧ Effective.Ten.Best (w ∘ σ) 0 := by
  obtain ⟨ρ,b,i,k,m,l,u⟩ := Effective.Ten.arrange_mark n
  have r : k ≠ i := fun e => u (congrArg _ e.symm)
  obtain ⟨σ,e,y,o,z⟩ := Slots.prescribed (w ∘ ρ) m l r
  let τ := Slots.positions.symm.trans σ
  have p : τ 0 = 0 := by
    change σ (Slots.positions.symm 0) = 0
    rw [show Slots.positions.symm 0 = 0 from Slots.positions.symm_apply_eq.mpr rfl,e]
  refine ⟨τ.trans ρ,⟨?_,?_⟩,?_⟩
  · simpa only [τ,Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply,y,o] using u
  · simpa only [τ,Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply] using z
  intro i
  change Effective.Ten.penalty (Effective.Ten.deviation ((w ∘ ρ) ∘ τ) 0) ≤
    Effective.Ten.penalty (Effective.Ten.deviation ((w ∘ ρ) ∘ τ) i)
  simpa only [Effective.Ten.deviation,(Effective.Ten.perm (w ∘ ρ) τ).1,
    Function.comp_apply,p] using b (τ i)

theorem fixed_base (h : Effective.Ten.Fixed D.2 D.1) (v : Effective.Ten.Best D.2 0) :
    ∃ a, Absolute.Base a (capStrip D) ∧
      (a ≠ .middle → (euler D:ℝ) < -0.014*Effective.Ten.mean D.2) := by
  obtain ⟨a,b,e⟩ := base_from_mark h v
  refine ⟨a,b,fun w => ?_⟩
  have y := e w
  rw [Absolute.grade,Effective.Ten.mass] at y
  linarith only [y,cap_euler D]
end

section
/-! One marking independent of d and a common pair of powers independent of N -/
open EPI.Mixed.Effective.Absolute
variable {a : Absolute.Zone} {x : Site} {f : ℝ}

theorem fixed_choose (h : Effective.Ten.Fixed D.2 D.1)
    (v : Effective.Ten.Best D.2 0) (l : CapOrder D.2) :
    ∃ (a : Absolute.Zone) (P : Powers) (x : Site) (f : ℝ),
      ∀ N : ℕ, ∃ z : ℚ, N < z.den ∧ FixedTrial a D P z x f ∧ Joint.{u} D P z := by
  obtain ⟨a,b,c⟩ := fixed_base h v
  obtain ⟨i,t⟩ := Absolute.select b (represents D)
  refine ⟨a,Absolute.powers a (EPI.Mixed.numbers D) i,Absolute.site a (capStrip D) i,
    score a (capStrip D) i,fun N => ?_⟩
  obtain ⟨z,k,r⟩ := t N
  have y := fixed_trial b c r
  exact ⟨z,k,y,y.joint l⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
