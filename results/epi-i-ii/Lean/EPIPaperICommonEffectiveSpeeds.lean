import EPIPaperICommonEffectiveCoordinates

/-! Numerical windows and rational speeds on every retained site -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! Uniform size, degree, and asymmetric test in both real boxes -/
variable {j : Row} {x : Site}

theorem Box.size (h : Box j x) : Size x := by
  rcases h with ⟨m,⟨d,e⟩,⟨t,u⟩,⟨a,b⟩,⟨c,f⟩⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by norm_num : (0:ℝ)<2*3.16227766016)] at e
  norm_num at e
  cases j <;> simp only [Row.v,Row.B,Row.mean,Row.α,Row.β] at *
  all_goals
    constructor <;> repeat' apply And.intro
  all_goals
    simp only [Site.N,Site.old,Site.tf,Site.a,Site.b,Site.ell]
    linarith only [m,d,e,t,u,a,b,c,f]

theorem Box.large (h : Box j x) :
    j.L < x.ell ∧ 889 < x.ell ∧ 3700 < x.a ∧ 9000 < x.b := by
  have v := h.size
  have p := h.scale
  cases j <;> simp only [Row.mean,Row.L] at p ⊢
  all_goals
    exact ⟨by linarith only [v.ell.1,p],by linarith only [v.ell.1,p],
      by linarith only [v.fast.1,p],by linarith only [v.slow.1,p]⟩
end

section
/-! No subdivision is required for the nominal slope, sum or speed -/
structure Envelope (x : Site) (A s t : ℝ) : Prop where
  lower : A*x.ell < x.a
  bot : 0 < x.b-(9+s)*x.a-2*x.e+9+2*0.74099999-2.412+s
  top : x.b-(9+t)*x.a-2*x.e+9+2*0.838-2.37+t < 0
  sum : 2*x.b-9*x.a-2*x.e+9+2*0.838-2.37+t < 2.472*x.a
  left : 2*0.404*2.391*x.b-(9+0.404*2.391^2)*x.a-2*x.e+9+2*0.838-2.37+t+
    0.404*x.a*0.021^2 < 0
  right : 0 < 2*0.4151*2.391*x.b-(9+0.4151*2.391^2)*x.a-2*x.e+
    9+2*0.74099999-2.412+s

theorem Box.uniform {x : Site} (h : Box .all x) (j : x.k ≤ 29 ∨ 0 ≤ x.s) :
    Envelope x 4.13 0.025 (1/15) := by
  rcases h with ⟨m,⟨d,e⟩,⟨t,u⟩,⟨a,b⟩,⟨c,f⟩⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by norm_num : (0:ℝ)<2*3.16227766016)] at e
  simp only [Row.v,Row.B,Row.mean,Row.α,Row.β] at m e t u b
  rcases j with j|j <;> constructor
  all_goals
    simp only [Site.a,Site.b,Site.ell,Site.e]
    linarith only [m,d,e,t,u,a,b,c,f,j]

theorem Box.high {x : Site} (h : Box .large x) :
    Envelope x 4.22 0.008 (1/15) := by
  rcases h with ⟨m,⟨d,e⟩,⟨t,u⟩,⟨a,b⟩,⟨c,f⟩⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by norm_num : (0:ℝ)<2*3.16227766016)] at e
  simp only [Row.v,Row.B,Row.mean,Row.α,Row.β] at m e t u b
  constructor
  all_goals
    simp only [Site.a,Site.b,Site.ell,Site.e]
    linarith only [m,d,e,t,u,a,b,c,f]
end

section
/-! Sharpen two bounds only when the next residue is at most twelve -/
theorem Box.fine {x : Site} (h : Box .all x) (r : x.k ≤ 12) :
    Envelope x 4.19 0.025 0.057 := by
  rcases h with ⟨m,⟨d,e⟩,⟨t,u⟩,⟨a,b⟩,⟨c,f⟩⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by norm_num : (0:ℝ)<2*3.16227766016)] at e
  simp only [Row.v,Row.B,Row.mean,Row.α,Row.β] at m e t u b
  constructor
  all_goals
    simp only [Site.a,Site.b,Site.ell,Site.e]
    linarith only [m,d,e,t,u,a,b,c,f,r]

theorem Box.positive {x : Site} (h : Box .all x) (r : x.k ≤ 12) (s : 0 ≤ x.s) :
    Envelope x 4.22 0.025 0.049 := by
  rcases h with ⟨m,⟨d,e⟩,⟨t,u⟩,⟨a,b⟩,⟨c,f⟩⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by norm_num : (0:ℝ)<2*3.16227766016)] at e
  simp only [Row.v,Row.B,Row.mean,Row.α,Row.β] at m e t u b
  constructor
  all_goals
    simp only [Site.a,Site.b,Site.ell,Site.e]
    linarith only [m,d,e,t,u,a,b,c,f,r,s]
end

section
/-! Keep the exact row parameters on the two-dimensional numerical window -/
namespace Site
variable (x : Site)
def ratio := x.b / x.a
def sigma (z : ℝ) := x.ratio-z*x.ratio^2
def delta (z : ℝ) := x.e+(9-z*x.ratio^2)*(x.a-1)/2
end Site

structure Numeric (j : Row) (x : Site) (f z : ℝ) : Prop where
  box : Box j x
  keep : j.keep x.s x.k
  loss : j.target f-0.00000001 < x.delta z ∧ x.delta z < j.target f

namespace Box

variable {j : Row} {x : Site}

theorem ratio (h : Box j x) : 2.37 < x.ratio ∧ x.ratio < 2.412 := by
  have p : 0 < x.a := by linarith only [h.large.2.2.1]
  rw [Site.ratio,lt_div_iff₀ p,div_lt_iff₀ p]
  exact h.size.ratio

theorem offset (h : Box j x) (z : ℝ) :
    Offset x.a x.b x.e z x.ratio (x.sigma z) (x.delta z) :=
  ⟨rfl,div_mul_cancel₀ _ (by linarith only [h.large.2.2.1] : x.a ≠ 0),rfl⟩

end Box

namespace Numeric

variable {j : Row} {x : Site} {f z : ℝ}

theorem nominal (h : Numeric j x f z) : 0.74099999 < x.delta z ∧ x.delta z ≤ 0.838 := by
  constructor <;> linarith only [h.loss.1,h.loss.2,(j.targets f).1,(j.targets f).2]

theorem envelope (h : Numeric j x f z) {A s t : ℝ} (k : Envelope x A s t) :
    s < x.sigma z ∧ x.sigma z < t ∧
    x.ratio+x.sigma z < 2.472 ∧ 0.404 < z ∧ z < 0.4151 := by
  have a : 1 < x.a := by linarith only [h.box.large.2.2.1]
  have o := h.box.offset z
  have i := h.box.ratio.1.le
  have u := h.box.ratio.2.le
  obtain ⟨l,r⟩ := o.bracket a i u h.nominal.1 h.nominal.2 k.bot k.top
  exact ⟨l,r,o.velocity a i u h.nominal.1 h.nominal.2 l r k.sum k.left k.right⟩

theorem uniform (h : Numeric .all x f z) : Envelope x 4.13 0.025 (1/15) := by
  apply h.box.uniform
  exact h.keep.resolve_left (by decide)

theorem zone (h : Numeric j x f z) : 0.008 < x.sigma z ∧ x.sigma z < 1/15 ∧
    x.ratio+x.sigma z < 2.472 ∧ 0.404 < z ∧ z < 0.4151 := by
  cases j with
  | all =>
    have w := h.envelope h.uniform
    exact ⟨by linarith only [w.1],w.2⟩
  | large => exact h.envelope h.box.high

end Numeric
end

end
end EPI.Mixed.Effective
