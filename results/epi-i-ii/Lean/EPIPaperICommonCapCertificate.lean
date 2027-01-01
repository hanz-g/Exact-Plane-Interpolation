import EPIPaperICommonEffectiveTotals
import EPIPaperICommonApplicationPrescribedRanks

/-! One physical marking and both Taylor tests in the two closed caps -/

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


section
/-! Pair an arbitrary marked class with the two fixed curve classes -/
def capStrip (D : Div) : Strip := Effective.Ten.strip D.2 D.1

theorem system_pair (D : Div) (d a b : ℕ) :
    pair D (systemClass d a b) =
      D.1*d-(Effective.Ten.total D.2*b+D.2 0*((a:ℤ)-b)) := by
  have t (i : Ten) : D.2 i*(systemClass d a b).2 i =
      D.2 i*b + if i=0 then D.2 i*((a:ℤ)-b) else 0 := by
    simp only [systemClass]
    split <;> ring
  rw [pair]
  simp only [t,sum_add_distrib,← sum_mul,Effective.Ten.total]
  simp [systemClass]

theorem represents (D : Div) : (capStrip D).Represents (EPI.Mixed.numbers D) := by
  have y : Kdot D = Effective.Ten.total D.2 - 3*D.1 := by
    simp [Kdot,pair,canonical,Effective.Ten.total]
    ring
  have a := system_pair D 67 23 21
  have b := system_pair D 6 1 2
  constructor <;>
    simp only [capStrip,Effective.Ten.strip,Effective.Ten.deviation,Effective.Ten.mean,
      EPI.Mixed.numbers,fast,slow,a,b,y] <;> push_cast <;> ring

theorem selected_window
    (a : Strip.Selected j g (EPI.Mixed.numbers D) i z) :
    EPI.Mixed.Window D (Strip.powers (EPI.Mixed.numbers D) i) z := by
  obtain ⟨u,v,w,_⟩ := a.numeric.zone
  have t := a.numeric.loss
  have e := j.targets (g.f i)
  rw [EPI.Mixed.Window,slack,a.exact.ratio,a.exact.delta]
  refine ⟨a.numeric.box.ratio.1.le,?_,v.le,w.le,?_,?_⟩
  · change 0 < (g.site i).sigma z
    linarith only [u]
  · linarith only [t.1,e.1]
  linarith only [t.2,e.2]
end

section
/-! Read both Taylor defects and both residual contacts on the original integral lattice -/
theorem cap_losses (D : Div) (P : Powers) (z : ℚ) :
    (EPI.Mixed.numbers D).ef P z = fastNeed D P z ∧
    (EPI.Mixed.numbers D).es P z = slowNeed D P z := by
  refine ⟨rfl,?_⟩
  simp only [Data.es,EPI.Mixed.numbers,slowNeed,slowLoss,mul_neg,sub_eq_add_neg]

theorem cap_pairs {x : Site} (h : Contact P z)
    (e : Exact x (EPI.Mixed.numbers D) P) :
    (pair (Mixed.residual D P) fast:ℝ) = x.tf ∧
    (pair (Mixed.residual D P) slow:ℝ) = x.ts ∧
    (Kdot (Mixed.residual D P):ℝ) = x.k := by
  obtain ⟨a,b,c⟩ := h.pairs D
  obtain ⟨k,f,s,_⟩ := x.identities
  have d : x.N = Kdot D := e.3
  rw [a,b,c,Data.tf,Data.ts]
  push_cast
  rw [← e.fast,← e.slow,← e.marked,← e.rest,← d]
  exact ⟨f,s,k⟩

theorem cap_order {x : Site} (h : Box j x) :
    x.a+3 < x.tf ∧ 2*x.ts < x.b ∧ 3*x.ell-37 ≤ x.ts ∧ x.ts ≤ 3*x.ell := by
  have p := h.size
  have l := h.large.2.1
  have s := h.residue
  rw [Site.ts]
  exact ⟨by linarith only [l,p.top,p.relative.1],by linarith only [l,s.1,p.relative.2.1],
    by linarith only [s.2],by linarith only [s.1]⟩
end

section
/-! The original two defects, two intersection products, and excluded slow values -/
structure Trial (j : Row) (D : Div) (P : Powers) (z : ℚ) (x : Site) (f : ℝ) : Prop where
  even : 2 ∣ P.a
  contact : Contact P z
  window : EPI.Mixed.Window D P z
  exact : Exact x (EPI.Mixed.numbers D) P
  numeric : Numeric j x f z
  crossed : Crossed j x f
  value : (euler (Mixed.residual D P):ℝ)-euler D=f*x.ell
  fneed : 0 < fastNeed D P z ∧ fastNeed D P z < P.a
  sneed : 0 < slowNeed D P z ∧ slowNeed D P z < pair (Mixed.residual D P) slow

theorem trial (h : Strip.Selected j g (EPI.Mixed.numbers D) i z) :
    Trial j D (Strip.powers (EPI.Mixed.numbers D) i) z (g.site i) (g.f i) := by
  have s := h.shares
  rw [(cap_losses _ _ _).1,(cap_losses _ _ _).2] at s
  refine ⟨h.even,h.contact,selected_window h,h.exact,h.numeric,h.crossed,?_,
    ⟨s.1,s.2.1⟩,s.2.2.1,?_⟩
  · rw [h.contact.residual_euler,h.value,add_sub_cancel_left]
  have m := s.2.2.2
  rw [← (cap_pairs h.contact h.exact).2.1] at m
  exact_mod_cast m

namespace Trial
variable {x : Site} {f : ℝ}

theorem contacts (t : Trial j D P z x f) :
    P.a+3 < pair (Mixed.residual D P) fast ∧ 2*pair (Mixed.residual D P) slow < P.b := by
  obtain ⟨a,b,_⟩ := cap_order t.numeric.box
  obtain ⟨u,v,_⟩ := cap_pairs t.contact t.exact
  rw [t.exact.fast,← u] at a
  rw [t.exact.slow,← v] at b
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

theorem avoid (t : Trial j D P z x f) :
    6*P.b < Kdot D+11*(-pair D slow) := by
  have h := t.numeric.box
  have p := h.size.avoid
  have m : 0 < x.M := by
    have u := h.scale
    cases j <;> norm_num [Row.mean] at u <;> linarith only [u]
  rw [t.exact.kd,t.exact.rest,t.exact.slow] at p
  have u : 6*(P.b:ℝ) < (EPI.Mixed.numbers D).k+11*((EPI.Mixed.numbers D).x:ℝ) := by
    linarith only [m,p]
  exact_mod_cast u

theorem delta (t : Trial j D P z x f) :
    pair (Mixed.residual D P) slow < euler (Mixed.residual D P)-euler D ∧
    euler (Mixed.residual D P)-euler D < pair (Mixed.residual D P) fast-1 := by
  have v := t.numeric.box
  obtain ⟨a,b,_⟩ := cap_pairs t.contact t.exact
  obtain ⟨l,u⟩ := t.crossed.interval
  have h : 0 < x.ell := by linarith only [v.large.2.1]
  have w : x.ts < f*x.ell ∧ f*x.ell < x.tf-1 :=
    ⟨lt_of_le_of_lt (cap_order v).2.2.2 (mul_lt_mul_of_pos_right l h),
      by linarith only [mul_le_mul_of_nonneg_right u h.le,v.size.top,v.large.2.1]⟩
  rw [← a,← b,← t.value] at w
  exact_mod_cast w
end Trial
end

section
/-! Choose the first mark and all actual loop positions once for every degree -/
/-- The fourth phase is free; a divisibility condition is needed only on the long loop. -/
def CapOrder (w : Ten → ℤ) : Prop :=
  w (Slots.positions 8) ≠ w (Slots.positions 9) ∧
  ∀ c : ℤ, 4 ∣ Slots.long (fun t => w (Slots.positions t)-c)

theorem cap_ordered {w : Ten → ℤ} (h : Effective.Ten.Marked j w) :
    ∃ σ : Equiv.Perm Ten, σ 0 = 0 ∧ CapOrder (w ∘ σ) := by
  obtain ⟨_,a,b,r,t,x⟩ := h
  have p : b ≠ a := fun e => x (congrArg w e.symm)
  obtain ⟨σ,e,y,u,z⟩ := Slots.prescribed w r t p
  refine ⟨Slots.positions.symm.trans σ,?_,?_,?_⟩
  · change σ (Slots.positions.symm 0) = 0
    rw [show Slots.positions.symm 0 = 0 from Slots.positions.symm_apply_eq.mpr rfl,e]
  · simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply,y,u] using x
  simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply] using z

theorem cap_arrange {w : Ten → ℤ} (p : ∀ i, 0 < w i)
    (b : Effective.Ten.theta w ≤ j.rho)
    (c : j=.large → 500000 ≤ Effective.Ten.mean w) (n : ∃ i k, w i ≠ w k) :
    ∃ σ : Equiv.Perm Ten, CapOrder (w ∘ σ) ∧
      ∀ d : ℤ, Effective.Ten.norm w ≤ d → (d:ℝ) ≤ Effective.Ten.norm w+EPI.Tail.r-3 →
        Band j (capStrip (d,w ∘ σ)) := by
  obtain ⟨σ,y,l⟩ := Effective.Ten.layout p b c n
  obtain ⟨τ,a,v⟩ := cap_ordered y
  refine ⟨τ.trans σ,v,fun d u z => ?_⟩
  have e : capStrip (d,w ∘ τ.trans σ) = Effective.Ten.strip (w ∘ σ) d := by
    change Effective.Ten.strip ((w ∘ σ) ∘ τ) d = _
    simp only [Effective.Ten.strip,Effective.Ten.deviation,(Effective.Ten.perm _ τ).1,
      Function.comp_apply,a]
  rw [e]
  exact l _ u z
end

section
/-! One physical marking supports the fast Taylor ranks and the finite asymmetric test -/
def Asymmetric (D : Div) (P : Powers) (z : ℚ) : Prop :=
  2 ≤ P.b ∧ 0 < (z:ℝ) ∧ (z:ℝ) < 1/2 ∧ 1 < P.a-(z:ℝ)*P.b ∧
  0 < slowNeed D P z ∧ slowNeed D P z < pair (Mixed.residual D P) slow ∧
  2*pair (Mixed.residual D P) slow < P.b ∧
  (oldClass D).2 (Slots.positions 8) ≠ (oldClass D).2 (Slots.positions 9) ∧
  ∀ n, n=P.b-1 ∨ n=P.b → Kdot D+11*(-pair D slow) ≠ 6*n

def Joint (D : Div) (P : Powers) (z : ℚ) : Prop :=
  Asymmetric D P z ∧ SlowData D P z ∧
  (longPhase D = 0 ∨ longPhase D = 1) ∧
  8 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions) - 4*longPhase D ∧
  Tested.{u} D P z Slots.positions

namespace Trial
variable {x : Site} {f : ℝ}

theorem asymmetric (t : Trial j D P z x f) (v : CapOrder D.2) : Asymmetric D P z := by
  have m := t.contact
  have k := t.avoid
  refine ⟨m.right,by linarith only [m.lower],m.upper,by linarith only [m.gap],
    t.sneed.1,t.sneed.2,t.contacts.2,?_,fun n h => by omega⟩
  have y := v.1
  simp [oldClass,canonical]
  exact y

theorem slow (t : Trial j D P z x f) : SlowData D P z := by
  obtain ⟨a,b⟩ := t.sneed
  have k := t.contacts.2
  exact ⟨t.contact,⟨a.le,by omega⟩,by omega,by omega⟩

theorem joint (t : Trial j D P z x f) (v : CapOrder D.2) : Joint.{u} D P z := by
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
end Trial
end

section
/-! From original positive integral weights to a common marked rank certificate -/
/-- Integer powers are fixed before any required lower bound on the reduced denominator. -/
def Ranked (j : Row) (D : Div) : Prop :=
  ∃ (P : Powers) (x : Site) (f : ℝ), x.M = Effective.Ten.mean D.2 ∧
    x.d = D.1 ∧ x.t = Effective.Ten.deviation D.2 0 ∧
    ∀ N : ℕ, ∃ z : ℚ, N < z.den ∧ Trial j D P z x f ∧ Joint.{u} D P z

theorem ranked (p : CapOrder D.2) (b : Band j (capStrip D)) : Ranked.{u} j D := by
  obtain ⟨i,w⟩ := Strip.select b (represents D)
  refine ⟨Strip.powers (EPI.Mixed.numbers D) i,(capStrip D).site i,(capStrip D).f i,
    rfl,rfl,rfl,fun N => ?_⟩
  obtain ⟨z,h,k⟩ := w N
  exact ⟨z,h,trial k,(trial k).joint p⟩

def Common (j : Row) (w : Ten → ℤ) : Prop :=
  ∃ σ : Equiv.Perm Ten, CapOrder (w ∘ σ) ∧
    ∀ d : ℤ, Effective.Ten.norm w ≤ d → (d:ℝ) ≤ Effective.Ten.norm w+EPI.Tail.r-3 →
      Ranked.{u} j (d,w ∘ σ)

theorem common {w : Ten → ℤ} (p : ∀ i, 0 < w i)
    (n : ∃ i k, w i ≠ w k) (b : Effective.Ten.theta w ≤ j.rho)
    (c : j=.large → 500000 ≤ Effective.Ten.mean w) : Common.{u} j w := by
  obtain ⟨σ,v,g⟩ := cap_arrange p b c n
  exact ⟨σ,v,fun d a t => ranked v (g d a t)⟩

theorem common_all {w : Ten → ℤ} (p : ∀ i, 0 < w i)
    (n : ∃ i k, w i ≠ w k) (b : Effective.Ten.theta w ≤ 0.000003) : Common.{u} .all w :=
  common p n b (by simp)

theorem common_large {w : Ten → ℤ} (p : ∀ i, 0 < w i)
    (n : ∃ i k, w i ≠ w k) (b : Effective.Ten.theta w ≤ 0.000425)
    (k : 500000 ≤ Effective.Ten.mean w ∨ 1581139 ≤ Effective.Ten.norm w) :
    Common.{u} .large w := by
  refine common p n b fun _ => ?_
  exact k.elim id fun h => (Effective.Ten.large p b h).threshold rfl

theorem common_gap {w : Ten → ℤ} (n : ∃ i k, w i ≠ w k) {d : ℝ}
    (a : 0 < d) (b : Effective.Ten.gap w d ≤ j.rho^2/2*d) (k : j=.large → 1581139 ≤ d)
    (v : Effective.Ten.Passes j w d) : Common.{u} j w := by
  obtain ⟨p,y,m⟩ := Effective.Ten.recover a ((Effective.Ten.gap_iff w d j).mp b) k v
  exact common p n y m
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
