import EPIPaperIEffectiveFixedBands

/-! Three affine boxes, outer index bounds and rational speeds at any denominator cutoff -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! On the two outer intervals the variance absorbs every restriction cost -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}

open Ten

theorem base_from_mark {m : Fin 10 → ℤ} (h : Fixed m d) (t : Best m 0) :
    ∃ a : Zone, Base a (strip m d) ∧
      (a ≠ .middle → 1+grade (mean m) d-mass m/2 < -0.014*mean m) := by
  have b := grade_bounds h.scale h.above h.below
  obtain ⟨s,l,r⟩ := t.estimates h
  have p : 0 ≤ mean m := by linarith only [h.scale]
  have q := mul_le_mul_of_nonneg_right root_bounds.1.le p
  have k := mul_le_mul_of_nonneg_right root_bounds.2.le p
  have z (a : Zone) (u : a.allows (mean m) (deviation m 0)) : Base a (strip m d) := by
    refine ⟨h.scale,⟨q.trans h.above,?_⟩,u,?_⟩
    · simp only [strip]
      linarith only [k,h.below]
    simp only [strip,Strip.A]
    unfold grade at b
    constructor <;> linarith only [b.1,b.2,h.scale,s,sq_nonneg (deviation m 0)]
  have w (e : deviation m 0 ≤ -0.000350*mean m ∨ 0.000095*mean m ≤ deviation m 0) :
      1+grade (mean m) d-mass m/2 < -0.014*mean m := by
    linarith only [b.2,t.outer h e,h.scale]
  rcases le_total (deviation m 0) (-0.000350*mean m) with x|x
  · exact ⟨.left,z .left ⟨l.le,x⟩,fun _ => w (Or.inl x)⟩
  rcases le_total (deviation m 0) (0.000095*mean m) with y|y
  · exact ⟨.middle,z .middle ⟨x,y⟩,fun i => (i rfl).elim⟩
  exact ⟨.right,z .right ⟨y,r.le⟩,fun _ => w (Or.inr y)⟩

end Absolute
end

section
/-! Uniform linear estimates on the three absolute-strip boxes -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

structure Rect (a : Zone) (x : Site) : Prop where
  scale : 158000 ≤ x.M
  degree : 3.16227766016*x.M ≤ x.d ∧ x.d ≤ 3.16227766017*x.M+0.0816
  mark : a.allows x.M x.t
  height : -32 ≤ x.s ∧ x.s ≤ 9
  index : (a.bottom:ℝ) ≤ x.k ∧ x.k ≤ a.top

structure Width (x : Site) : Prop where
  ell : 0.0087*x.M < x.ell ∧ x.ell < 0.0094*x.M
  fast : 0.038*x.M < x.a ∧ x.a < 0.039*x.M
  slow : 0.0895*x.M < x.b ∧ x.b < 0.093*x.M
  ratio : 2.37*x.a < x.b ∧ x.b < 2.435*x.a
  relative : 4.10*x.ell < x.a ∧ x.a < 4.45*x.ell ∧ 9.7*x.ell < x.b
  top : 13*x.ell < x.tf
  avoid : 0.21*x.M < x.N+11*x.old-6*x.b

theorem Rect.width (h : Rect a x) : Width x := by
  rcases h with ⟨m,⟨d,e⟩,w,⟨s,t⟩,⟨l,u⟩⟩
  cases a <;> simp only [Zone.allows,Zone.bottom,Zone.top,Int.cast_neg,Int.cast_zero,Int.cast_ofNat] at w l u
  all_goals
    constructor <;> repeat' apply And.intro
  all_goals
    simp only [Site.N,Site.old,Site.tf,Site.a,Site.b,Site.ell]
    linarith only [m,d,e,w.1,w.2,s,t,l,u]

theorem Rect.room (h : Rect a x) : 1374 < x.ell ∧ 6000 < x.a ∧ 14000 < x.b := by
  obtain ⟨l,p,b,_⟩ := h.width
  exact ⟨by linarith only [l.1,h.scale],by linarith only [p.1,h.scale],
    by linarith only [b.1,h.scale]⟩

theorem Rect.index_bounds (h : Rect a x) : -38 ≤ x.k ∧ x.k ≤ 55 := by
  have y := h.index
  cases a <;> norm_num [Zone.bottom,Zone.top] at y <;>
    constructor <;> linarith only [y.1,y.2]

end Absolute
end

section
/-! Affine speed bounds for the larger range of ratios in the absolute strip -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

structure Limits (x : Site) : Prop where
  bottom : 0 < x.b-(9+0.0005)*x.a-2*x.e+9+2*0.74099999-2.435+0.0005
  top : x.b-(9+1/15)*x.a-2*x.e+9+2*0.838-2.37+1/15 < 0
  sum : 2*x.b-9*x.a-2*x.e+9+2*0.838-2.37+1/15 < 2.472*x.a
  left : 2*0.404*2.391*x.b-(9+0.404*2.391^2)*x.a-2*x.e+9+2*0.838-2.37+1/15+
    0.404*x.a*0.044^2 < 0
  right : 0 < 2*0.4151*2.391*x.b-(9+0.4151*2.391^2)*x.a-2*x.e+
    9+2*0.74099999-2.435+0.0005

theorem Rect.limits (h : Rect a x) : Limits x := by
  rcases h with ⟨m,⟨d,e⟩,w,⟨s,t⟩,⟨l,u⟩⟩
  cases a <;> simp only [Zone.allows,Zone.bottom,Zone.top,Int.cast_neg,Int.cast_zero,Int.cast_ofNat] at w l u
  all_goals
    constructor
  all_goals
    simp only [Site.a,Site.b,Site.e]
    linarith only [m,d,e,w.1,w.2,s,t,l,u]

theorem Rect.ratio (h : Rect a x) : 2.37 < x.ratio ∧ x.ratio < 2.435 := by
  have p : 0 < x.a := by linarith only [h.room.2.1]
  rw [Site.ratio,lt_div_iff₀ p,div_lt_iff₀ p]
  exact h.width.ratio

theorem Rect.offset (h : Rect a x) (z : ℝ) :
    Offset x.a x.b x.e z x.ratio (x.sigma z) (x.delta z) :=
  ⟨rfl,div_mul_cancel₀ _ (by linarith only [h.room.2.1] : x.a ≠ 0),rfl⟩

end Absolute
end

section
/-! A nominal offset chosen after fixing the lattice site -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

structure Level (a : Zone) (x : Site) (f : ℝ) : Prop where
  box : Rect a x
  floor : 3.32 < f
  top : f ≤ 5.53
  center : a = .middle → 3 ≤ x.s → 4.04 < f

structure Speed (a : Zone) (x : Site) (f z : ℝ) : Prop extends Level a x f where
  loss : Row.all.target f-0.00000001 < x.delta z ∧ x.delta z < Row.all.target f

theorem Level.choose (h : Level a x f) (N : ℕ) :
    ∃ z : ℚ, N < z.den ∧ Speed a x f z := by
  let T := Row.all.target f
  let r := x.ratio
  let u := r^2*(x.a-1)/2
  let v := x.e+9*(x.a-1)/2
  have p : 0 < r := by unfold r;linarith only [h.box.ratio.1]
  have q : 0 < x.a-1 := by linarith only [h.box.room.2.1]
  have e : 0 < u := by unfold u; positivity
  have l : (v-T)/u < (v-T+0.00000001)/u :=
    (div_lt_div_iff_of_pos_right e).mpr (by linarith)
  obtain ⟨z,s,t,b⟩ := large_denominator l N
  have w : x.delta z = v-(z:ℝ)*u := by unfold Site.delta v u r; ring
  refine ⟨z,b,h,?_⟩
  change T-_ < _ ∧ _ < T
  rw [w]
  constructor <;> linarith only [(div_lt_iff₀ e).mp s,(lt_div_iff₀ e).mp t]

theorem Speed.nominal {z : ℝ} (n : Speed a x f z) :
    0.74099999 < x.delta z ∧ x.delta z ≤ 0.838 := by
  constructor <;> linarith only [n.loss.1,n.loss.2,(Row.all.targets f).1,(Row.all.targets f).2]

end Absolute
end

section
/-! Nominal speed constraints following from the three interval bounds -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

theorem Speed.sigma {z : ℝ} (n : Speed a x f z) :
    0.0005 < x.sigma z ∧ x.sigma z < 1/15 := by
  have h : 0 < x.a - 1 := by linarith only [n.box.room.2.1]
  have o := n.box.offset z
  have k := n.box.limits
  constructor
  · apply (mul_lt_mul_iff_right₀ h).mp
    linarith only [o.sigma 0.0005,n.nominal.1,n.box.ratio.2,k.bottom]
  apply (mul_lt_mul_iff_right₀ h).mp
  linarith only [o.sigma (1/15),n.nominal.2,n.box.ratio.1,k.top]

theorem Speed.zone {z : ℝ} (n : Speed a x f z) :
    0.0005 < x.sigma z ∧ x.sigma z < 1/15 ∧
    x.ratio+x.sigma z < 2.472 ∧ 0.404 < z ∧ z < 0.4151 := by
  have o := n.box.offset z
  have k := n.box.limits
  obtain ⟨p,q⟩ := n.box.ratio
  obtain ⟨l,u⟩ := n.nominal
  obtain ⟨i,j⟩ := n.sigma
  have ac : 0 < x.a := by linarith only [n.box.room.2.1]
  have tc : 0 < x.ratio := by linarith only [p]
  have bnd : (x.ratio-2.391)^2 ≤ 0.044^2 := by
    have s := mul_nonneg (by linarith only [p] : 0 ≤ x.ratio-2.347) (sub_nonneg.mpr q.le)
    linarith only [s]
  have m : 0 < x.a*x.ratio^2 := by positivity
  refine ⟨i,j,(mul_lt_mul_iff_right₀ ac).mp ?_,(mul_lt_mul_iff_right₀ m).mp ?_,
    (mul_lt_mul_iff_right₀ m).mp ?_⟩
  · linarith only [o.sum,p,u,j,k.sum]
  · linarith only [o.speed 0.404 2.391,p,u,j,k.left,mul_le_mul_of_nonneg_left bnd ac.le]
  linarith only [o.speed 0.4151 2.391,q,l,i,k.right,mul_nonneg ac.le (sq_nonneg (x.ratio-2.391))]

end Absolute
end

end
end EPI.Mixed.Effective
