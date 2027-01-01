import EPIPaperICommonEffectiveTotals

/-! One prime bound and the two estimates for the linked maximum -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! Both small residual estimates in the effective strip -/
namespace Site
variable {j : Row} {x : Site} {f χ H W : ℝ}

def fastSquare (x : Site) (f χ : ℝ) :=
  χ+f*x.ell-x.tf+(x.k-11)*(x.k-10)/2

def slowEuler (x : Site) (f χ : ℝ) := χ+f*x.ell-x.ts

def slowSquare (x : Site) (f χ : ℝ) := 2*x.slowEuler f χ - 2 + x.k*(x.k-1)

/-- Half the projected square is used in the moving part bound. -/
def Moving (x : Site) (H u : ℝ) :=
  0 < H → 0 ≤ u ∧ H ≤ max (2+u) (max (1+x.ell/3) (1+3*x.s))

theorem costs (b : Box j x) :
    (x.k-11)*(x.k-10)/2 ≤ 351 ∧ x.k*(x.k-1)/2 ≤ 666 := by
  obtain ⟨l,u⟩ := b.residue
  have t := mul_nonneg l (sub_nonneg.mpr u)
  constructor <;> linarith only [t,l,u]

theorem fast_moving (b : Box j x) (t : Crossed j x f)
    (h : x.Moving H (x.fastSquare f χ)) : H ≤ max 0 χ := by
  by_cases p : 0 < H
  · obtain ⟨s,y⟩ := h p
    have l := b.large.2.1
    have u : x.fastSquare f χ ≤ χ-7.30*x.ell+351 := by
      rw [fastSquare]
      linarith only [b.size.top,(costs b).1,
        mul_le_mul_of_nonneg_right t.interval.2 (by linarith only [l] : 0 ≤ x.ell)]
    apply le_trans y
    apply le_trans _ (le_max_right 0 χ)
    rw [max_le_iff,max_le_iff]
    exact ⟨by linarith only [u,l],by linarith only [u,l,s],
      by linarith only [u,l,s,b.size.small.2]⟩
  exact (le_of_not_gt p).trans (le_max_left _ _)

theorem slow_margin (b : Box j x) (t : Crossed j x f) :
    0 < f*x.ell-x.ts := by
  have l := b.large.2.1
  rw [ts]
  linarith only [b.residue.1,
    mul_lt_mul_of_pos_right t.interval.1 (by linarith only [l] : 0 < x.ell)]

theorem slow_moving (b : Box j x) (t : Crossed j x f) (v : 3 ≤ x.s)
    (p : x.slowEuler f χ ≤ j.c₀*x.ell)
    (h : x.Moving H (x.slowSquare f χ/2)) : H < f*x.ell-x.ts := by
  by_cases y : 0 < H
  · have l := b.large.1
    have u : 2+x.slowSquare f χ/2 ≤ j.c₀*x.ell+667 := by
      rw [slowSquare]
      linarith only [p,(costs b).2]
    have r := mul_lt_mul_of_pos_right (t.higher v)
      (by linarith only [b.large.2.1] : 0 < x.ell)
    apply lt_of_le_of_lt (h y).2
    rw [max_lt_iff,max_lt_iff,ts]
    have q := b.size.small.2
    have d := b.residue.1
    cases j <;> simp only [Row.L,Row.c₀,Row.floor1] at l u r
    all_goals exact ⟨by linarith only [r,u,l,d],by linarith only [r,l,d],
      by linarith only [r,l,d,q]⟩
  exact lt_of_le_of_lt (le_of_not_gt y) (slow_margin b t)
end Site
end

section
/-! One completing-square bound suffices for both caps, including timelike primes -/
namespace Site
variable {j : Row} {x : Site} {f χ H W : ℝ}

def slope : Row → ℝ
  | .all => 0.256
  | .large => 2.611

def coefficient : Row → ℝ
  | .all => 0.875
  | .large => 0.975

theorem positive (j : Row) : 0 < slope j ∧ 0 < coefficient j := by
  cases j <;> norm_num [slope,coefficient]

theorem tax (h : Box j x) (v : W ≤ j.v*x.M^2) :
    111*(x.k^2+W) < coefficient j*slope j*x.ell^2 := by
  have m : 0 < x.M := by
    have p := h.scale
    cases j <;> norm_num [Row.mean] at p <;> linarith only [p]
  have u := pow_le_pow_left₀ h.residue.1 h.residue.2 2
  have t := pow_lt_pow_left₀ h.size.ell.1 (by positivity) (by decide : (2:ℕ)≠0)
  have l := pow_lt_pow_left₀ h.large.1 (by cases j <;> norm_num [Row.L])
    (by decide : (2:ℕ)≠0)
  cases j <;> simp only [Row.v,Row.L,coefficient,slope] at l v ⊢ <;> linarith only [u,v,t,l]

theorem high_index (h : Box j x) (w : j.c₀*x.ell < x.slowEuler f χ) :
    slope j*x.ell < x.slowSquare f χ-x.k^2 ∧
    coefficient j*x.ell ≤ x.ell-111 := by
  have l := h.large.1
  have t := h.residue.2
  rw [slowSquare]
  cases j <;> simp only [Row.c₀,Row.L,coefficient,slope] at l w ⊢
  all_goals constructor <;> linarith only [l,t,w]

theorem uniform (h : Box j x) (v : W ≤ j.v*x.M^2)
    (w : j.c₀*x.ell < x.slowEuler f χ) :
    x.k^2 < x.slowSquare f χ ∧
    111*(x.slowSquare f χ+W) < x.ell*(x.slowSquare f χ-x.k^2) := by
  obtain ⟨l,r⟩ := high_index h w
  have a : 0 < x.ell := by linarith only [h.large.2.1]
  have b := mul_pos (positive j).1 a
  have c := mul_pos (positive j).2 a
  have d := mul_le_mul r l.le b.le (c.le.trans r)
  exact ⟨sub_pos.mp (b.trans l),by linarith only [d,tax h v]⟩
end Site
end

section
/-! Clear the square in the prime inequality without separating null and timelike projections -/
namespace Site
variable {j : Row} {x : Site} {f χ H W : ℝ}

structure Clearance (x : Site) (f χ W : ℝ) : Prop where
  identity : 2*x.ell*(x.s-3)=x.slowSquare f χ+W
  square : x.k^2 < x.slowSquare f χ
  height : 0 < x.s-3
  distance : 222*(x.s-3) < x.slowSquare f χ-x.k^2

theorem clearance (h : Box j x) (v : W ≤ j.v*x.M^2) (a : 0 ≤ W)
    (eq : 2*x.ell*(x.s-3)=x.slowSquare f χ+W)
    (w : j.c₀*x.ell < x.slowEuler f χ) : Clearance x f χ W := by
  obtain ⟨z,y⟩ := uniform h v w
  have t : 0 < x.ell := by linarith only [h.large.2.1]
  refine ⟨eq,z,(mul_pos_iff_of_pos_left (show 0 < 2*x.ell by positivity)).mp ?_,?_⟩
  · linarith only [eq,a,z,sq_nonneg x.k]
  apply (mul_lt_mul_iff_right₀ t).mp
  linarith only [eq,y]

theorem clearance_step (h : Box j x) (t : Clearance x f χ W) {p : ℝ} (u : 1 ≤ p) :
    0 < x.ell*p-3*x.k ∧
    p*(W+x.k^2) < 2*(x.ell*p-3*x.k)*(x.s-3) := by
  have g := sub_pos.mpr t.square
  have b : 0 < x.ell := by linarith only [h.large.2.1]
  constructor
  · linarith only [h.large.2.1,h.residue.2,mul_le_mul_of_nonneg_left u b.le]
  linarith only [congrArg (fun r => p*r) t.identity,mul_le_mul_of_nonneg_right u g.le,
    mul_le_mul_of_nonneg_right h.residue.2 t.height.le,t.distance]

theorem prime (h : Box j x) (t : Clearance x f χ W)
    {p q Y H : ℝ} (u : 1 ≤ p) (v : 0 ≤ q)
    (cs : Y^2 ≤ 2*p*q*(W+x.k^2))
    (bound : x.ell*p+(x.s-3)*q-Y-3*x.k ≤ 3*H) : 0 < H := by
  obtain ⟨a,b⟩ := clearance_step h t u
  rcases v.eq_or_lt with z|z
  · subst q
    rw [mul_zero,zero_mul] at cs
    have y : Y ≤ 0 := by nlinarith only [cs]
    linarith only [a,y,bound]
  let A := x.ell*p-3*x.k
  let B := (x.s-3)*q
  have y : Y^2 < (A+B)^2 := by
    unfold A B
    linarith only [cs,mul_lt_mul_of_pos_right b z,sq_nonneg (x.ell*p-3*x.k-(x.s-3)*q)]
  have g : 0 < A+B := add_pos a (mul_pos t.height z)
  have k : Y < A+B := by nlinarith only [y,g]
  unfold A B at k
  linarith only [k,bound]
end Site
end

section
/-! Apply the two moving estimates directly to the linked maximum -/
namespace Site
variable {j : Row} {x : Site} {f χ H W : ℝ}

/-- The geometric inputs are kept separate. Only a sufficiently large slow Euler
index calls the adjoint step. In particular no maximal-rank assertion on the fast
residual is used. -/
structure Inputs (x : Site) (f χ W F H : ℝ) : Prop where
  fast : x.Moving F (x.fastSquare f χ)
  negative : x.s < 3 → H ≤ 0
  moving : x.Moving H (x.slowSquare f χ/2)
  adjoint : x.Clearance f χ W → H ≤ x.slowEuler f χ

theorem linked {F : ℝ} (b : Box j x) (t : Crossed j x f)
    (a : 0 ≤ W) (v : W ≤ j.v*x.M^2)
    (eq : 2*x.ell*(x.s-3)=x.slowSquare f χ+W) (h : x.Inputs f χ W F H) :
    max F (H+x.ts-f*x.ell) ≤ max 0 χ := by
  refine max_le (fast_moving b t h.fast) ?_
  rcases lt_or_ge x.s 3 with u|u
  · exact le_trans (by linarith only [h.negative u,slow_margin b t]) (le_max_left _ _)
  rcases le_or_gt (x.slowEuler f χ) (j.c₀*x.ell) with w|w
  · have m := slow_moving b t u w h.moving
    exact le_trans (by linarith only [m]) (le_max_left _ _)
  have m := h.adjoint (clearance b v a eq w)
  rw [slowEuler] at m
  exact le_trans (by linarith only [m]) (le_max_right _ _)
end Site
end

end
end EPI.Mixed.Effective
