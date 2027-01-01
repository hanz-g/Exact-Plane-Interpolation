import EPIPaperICommonTwinSeparate

/-! The rational speed can be chosen with arbitrarily large denominator on either lift. -/

namespace EPI.Mixed.Effective.Twin
noncomputable section
set_option autoImplicit false
open EPI.Tail Finset
variable {g : Strip} {x y : Site} {i l : ℤ} {r : Bool} {f χ H W z : ℝ} {P : Powers}


section
/-! A single nominal speed interval realizes all contact inequalities for either crossing. -/
structure Speed (x : Site) (z : ℝ) : Prop where
  box : Rectangle x
  loss : 0.74099999 < x.delta z ∧ x.delta z < 0.741

theorem Rectangle.offset (h : Rectangle x) (z : ℝ) :
    Offset x.a x.b x.e z x.ratio (x.sigma z) (x.delta z) :=
  ⟨rfl,div_mul_cancel₀ _ (by linarith only [h.room.2.1] : x.a ≠ 0),rfl⟩

theorem Speed.zone (h : Speed x z) :
    0.008 < x.sigma z ∧ x.sigma z < 1/15 ∧
    x.ratio+x.sigma z < 2.472 ∧ 0.404 < z ∧ z < 0.4151 := by
  have a : 1 < x.a := by linarith only [h.box.room.2.1]
  have o := h.box.offset z
  have k := h.box.speed
  have i := h.box.ratio.1.le
  have u := h.box.ratio.2.le
  have v : x.delta z ≤ 0.838 := by linarith only [h.loss.2]
  obtain ⟨l,r⟩ := o.bracket a i u h.loss.1 v k.bot k.top
  exact ⟨l,r,o.velocity a i u h.loss.1 v l r k.sum k.left k.right⟩

theorem Rectangle.choose {d : Data} (p : Rectangle x) (h : Exact x d P) (N : ℕ) :
    ∃ z : ℚ, N < z.den ∧ Speed x z := by
  have a : 1 < (P.a:ℝ) := by rw [← h.fast]; linarith only [p.room.2.1]
  have g := p.ratio
  rw [← h.ratio] at g
  obtain ⟨z,v,_,_,r,t⟩ := realize d P a g.1.le g.2.le 0.741 N
  rw [h.delta] at r t
  exact ⟨z,v,p,by linarith only [r],t⟩

theorem Speed.contact {d : Data} (h : Exact x d P) {z : ℚ} (n : Speed x z) (w : P.b.toNat < z.den) :
    Contact P z := by
  have a := n.box.room.2.1
  have b := n.box.room.2.2
  have g := n.box.ratio
  have t := n.zone
  have p := n.box.offset z
  have u : 0 < x.ratio := by linarith only [g.1]
  refine ⟨?_,?_,w,by linarith only [t.2.2.2.1],by linarith only [t.2.2.2.2],?_,?_⟩
  · exact_mod_cast (show (1:ℝ) < P.a by rw [← h.fast]; linarith only [a])
  · exact_mod_cast (show (1:ℝ) < P.b by rw [← h.slow]; linarith only [b])
  · rw [← h.fast,← h.slow,← p.ratio]
    have y : x.ratio/2 < z*x.ratio^2 := by
      linarith only [p.slope,t.2.1,g.1]
    apply (mul_lt_mul_iff_right₀ u).mp
    linarith only [mul_lt_mul_of_pos_right y (by linarith only [a] : 0 < x.a)]
  rw [← h.fast,← h.slow,← p.ratio]
  apply (mul_lt_mul_iff_right₀ u).mp
  have v : 2.412 < x.a*x.sigma z := by nlinarith only [a,t.1]
  linarith only [v,g.2,congrArg (x.a * ·) p.slope]
end

section
/-! The same target and the signed discrepancy cover both losses at any selected crossing. -/
open Numeric
variable {ε F : ℝ}

theorem Speed.fraction (n : Speed x z) {s t : ℝ}
    (p : 0 ≤ s) (a : s < x.sigma z) (b : x.sigma z < t)
    (r : |ε| ≤ 0.0325)
    (e : F=1.5-x.delta z-x.sigma z*(1+1/x.ratio)/2-x.ratio*ε) :
    loCost 0.741 t < F ∧ F < hiCost 0.741 s := by
  have l := n.box.ratio.1
  have u := n.box.ratio.2
  have g : 0 < x.ratio := by linarith only [l]
  have h := one_div_le_one_div_of_le g u.le
  have k := one_div_le_one_div_of_le (by norm_num) l.le
  have w : 0 < 1+1/x.ratio := by positivity
  have v : 0 < t := p.trans_lt (a.trans b)
  have m : x.sigma z*(1+1/x.ratio) < t*(1+1/2.37) :=
    (mul_lt_mul_of_pos_right b w).trans_le
      (mul_le_mul_of_nonneg_left (add_le_add_right k _) v.le)
  have d : s*(1+1/2.412) < x.sigma z*(1+1/x.ratio) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right h _) p).trans_lt
      (mul_lt_mul_of_pos_right a w)
  obtain ⟨y,q⟩ := abs_le.mp r
  unfold loCost hiCost
  constructor
  · linarith only [e,m,n.loss.2,mul_le_mul_of_nonneg_left q g.le,u]
  linarith only [e,d,n.loss.1,mul_le_mul_of_nonneg_left y g.le,u]

theorem Speed.covers (h : Speed x z) (v : Share x z F) : Covers x F 3.585 5.66 := by
  obtain ⟨ε,r,b⟩ := v.value
  obtain ⟨l,u,_⟩ := h.zone
  have w := h.fraction (by norm_num) l u r b
  norm_num [loCost,hiCost] at w
  have p : 0 < x.a := by linarith only [h.box.room.2.1]
  have d := mul_lt_mul_of_pos_right w.1 p
  have t := mul_lt_mul_of_pos_right w.2 p
  refine ⟨by linarith only [w.1],by linarith only [w.2],?_,?_⟩
  · linarith only [t,h.box.size.relative.1,h.box.pos]
  rw [Site.ts]
  linarith only [d,h.box.speed.lower,h.box.residue.2,h.box.room.1]

theorem Speed.room (h : Speed x z) (v : Share x z F) (p : 4.46 < f) (u : f ≤ 5.63) :
    0 < F ∧ F < 1 ∧ F*x.a < f*x.ell ∧ f*x.ell < F*x.a+x.ts :=
  (h.covers v).split h.box.pos (by linarith only [p]) (by linarith only [u])
end

section
/-! Carry the strict real split to the two integral jet deficits on the original data. -/
variable {y : Data}
theorem Speed.share (h : Exact x y P) (n : Speed x z) :
    Numeric.Share x z ((y.ef P z:ℝ)/x.a) := by
  have t : 9000 < P.b := by
    exact_mod_cast (show (9000:ℝ) < P.b by rw [← h.slow]; exact n.box.room.2.2.1)
  have s : 3700 < P.a := by
    exact_mod_cast (show (3700:ℝ) < P.a by rw [← h.fast]; exact n.box.room.2.1)
  obtain ⟨u,v⟩ := n.zone.2.2.2
  refine ⟨discrepancy P.b.toNat z,ten_centers (by omega) u.le v.le,?_⟩
  have p : 0 < x.ratio := by linarith only [n.box.ratio.1]
  rw [h.fast,y.fast_identity _ _ (by omega) (by omega),h.ratio,h.delta,Site.sigma]
  field_simp
  ring

theorem Speed.split (h : Exact x y P) (n : Speed x z) (l : 4.46 < f) (u : f ≤ 5.63)
    (eq : y.deficit P = f*x.ell) :
    0 < y.ef P z ∧ y.ef P z < P.a ∧ 0 < y.es P z ∧ (y.es P z:ℝ) < x.ts := by
  obtain ⟨p,q,u,v⟩ := n.room (n.share h) l u
  have a : 0 < x.a := by linarith only [n.box.room.2.1]
  rw [div_mul_cancel₀ _ a.ne'] at u v
  have e := (y.split P z).trans eq
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < y.ef P z by linarith only [(lt_div_iff₀ a).mp p])
  · have r := (div_lt_iff₀ a).mp q
    rw [h.fast,one_mul] at r
    exact_mod_cast r
  · exact_mod_cast (show (0:ℝ) < y.es P z by linarith only [e,u])
  linarith only [e,v]
end

section
/-! Turn a chosen crossing into integer powers and a rational speed of arbitrary denominator without changing the height. -/
variable {d : Data}

theorem integral (h : g.Represents d) (r : Bool) (i : ℤ) :
    Exact (site r g i) d (orders r g d i) := by
  have m := congrArg (fun a : ℤ => (a:ℝ)) (integer r g d i).1
  have u := congrArg (fun a : ℤ => (a:ℝ)) (integer r g d i).2
  push_cast at m u
  have a : (site r g i).a = (orders r g d i).a := by
    simp only [Site.a,site,Strip.start]
    linarith only [m]
  have e : (site r g i).N=d.k := h.kd
  have t : (site r g i).k=lift r g i := rfl
  refine ⟨a,?_,e,h.marked,h.rest⟩
  linarith only [a,e,(site r g i).identities.1,u,t]

theorem Range.deficit (w : Range g) (h : g.Represents d) (z : Hit r g i) :
    d.deficit (orders r g d i) = score r g i*(site r g i).ell := by
  have v : q r g i*(site r g i).ell=g.A+J (site r g i).k :=
    div_mul_cancel₀ _ (w.box z.inside r).pos.ne'
  have a := integral h r i
  rw [score,sub_mul,v,Data.deficit,Data.change,← a.fast,← a.slow,← a.marked,← a.rest]
  simp only [J,Strip.A,Site.a,Site.b,Site.e,Site.old,Site.ell,site]
  ring

structure Realized (d : Data) (P : Powers) (x : Site) (f : ℝ) (z : ℚ) : Prop where
  even : 2 ∣ P.a
  contact : Contact P z
  exact : Exact x d P
  value : d.deficit P=f*x.ell
  speed : Speed x z
  interval : 4.46 < f ∧ f ≤ 5.63
  neg : x.k < 0 → 16 ≤ x.s
  high : 38 < x.k → x.s < 16
  shares : 0 < d.ef P z ∧ d.ef P z < P.a ∧ 0 < d.es P z ∧ (d.es P z:ℝ) < x.ts

theorem Range.select (w : Range g) (h : g.Represents d) (u : Hit r g i) (N : ℕ) :
    ∃ z : ℚ, N < z.den ∧ Realized d (orders r g d i) (site r g i) (score r g i) z := by
  have a := integral h r i
  have j := w.deficit h u
  obtain ⟨z,p,b⟩ := (w.box u.inside r).choose a (max N (orders r g d i).b.toNat)
  obtain ⟨m,v⟩ := max_lt_iff.mp p
  obtain ⟨_,_,c,t⟩ := change r g i
  refine ⟨z,m,even r g d i,b.contact a v,a,j,b,⟨u.floor,u.top⟩,?_,?_,b.split a u.floor u.top j⟩
  · intro y; apply c; exact_mod_cast (show (lift r g i:ℝ)<0 from y)
  intro y; apply t; exact_mod_cast (show 38<(lift r g i:ℝ) from y)
end

end
end EPI.Mixed.Effective.Twin
