import EPIPaperICommonAbsoluteCross
import EPIPaperICommonCapRemoval

/-! Removing both systems and bounding the slow contribution with one product inequality -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! One rectangular inequality replaces the split into small and large intersection heights -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

theorem rectangle_budget {p L k n : ℝ} (e : 1374 < L) (s : 0 ≤ p) (t : p ≤ 12)
    (l : 0 ≤ k) (u : k ≤ 37) (b : 3*n ≤ L) (c : 2*n*p ≤ k^2+2*k*p) :
    (n+1)*(p+1) < 0.901*L := by
  have q : 2*n*p ≤ 1369+74*p := by
    linarith only [c,pow_le_pow_left₀ l u 2,mul_le_mul_of_nonneg_right u s]
  have y : 38*n*p < 94*(L/3) := by linarith only [e,q,t]
  have w := mul_nonneg (show 0 ≤ L/3-n by linarith only [b])
    (show 0 ≤ L/3-38*p by linarith only [e,t])
  have r : n+38*p < L/3+94 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < L/3 by linarith only [e])).mp
    linarith only [y,w]
  linarith only [q,r,e]

theorem side_budget {n : ℝ} (b : Rect a x) (d : χ < -0.014*x.M)
    (r : 3*n ≤ x.ell) (c : 2*n*x.height ≤ x.slowSquare f χ) :
    (n+1)*(x.height+1) < f*x.ell-x.ts := by
  have k := b.index_bounds
  have p : x.k*(x.k-1) ≤ 2970 := by
    linarith only [mul_nonneg (sub_nonneg.mpr k.1) (sub_nonneg.mpr k.2),k.2]
  have u : x.height ≤ 18 := by unfold Site.height;linarith only [b.height.2]
  rw [Site.slowSquare,Site.slowEuler] at c
  linarith only [r,c,p,u,d,b.scale,b.width.ell.2]

theorem allowance (b : Level a x f) : 0 < f*x.ell-x.ts := by
  have e := b.box.room.1
  unfold Site.ts
  linarith only [mul_lt_mul_of_pos_right b.floor (by linarith only [e] : 0 < x.ell),
    b.box.index_bounds.1,e]

theorem middle_budget {n : ℝ} (b : Level .middle x f) (s : x.s-f < 1.31)
    (r : 3*n ≤ x.ell) (p : 0 ≤ x.height)
    (c : 2*n*x.height ≤ x.k^2+2*x.k*x.height) :
    (n+1)*(x.height+1) < f*x.ell-x.ts := by
  have k := b.box.index
  norm_num [Zone.bottom,Zone.top] at k
  have e := b.box.room.1
  have u : x.height ≤ 12 := by unfold Site.height;linarith only [b.top,s]
  have g := b.center rfl (by unfold Site.height at p;linarith only [p])
  have w := rectangle_budget e p u k.1 k.2 r c
  rw [Site.ts]
  linarith only [w,k.1,e,mul_lt_mul_of_pos_right g (by linarith only [e] : 0 < x.ell)]

end Absolute
end

section
/-! Only a nonnegative middle lift can require the translated adjoint -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

theorem Selected.room (h : Selected a g y i z) (b : Base a g) :
    (site a g i).s-score a g i < 1.31 := by
  have u : (index a i:ℝ) ≤ a.top := h.numeric.box.index.2
  have k : keep a i := by unfold keep;exact_mod_cast u
  rw [score,sub_sub_cancel]
  exact (offset_bounds b ⟨k,h.numeric.box.height⟩).2

theorem remove_slow {H : ℝ} (b : Level a x f) (s : x.s-f < 1.31)
    (d : a ≠ .middle → χ < -0.014*x.M)
    (h : Site.Removes H x.ell x.height (x.slowSquare f χ))
    (u : a = .middle → x.k^2+2*x.k*x.height < x.slowSquare f χ → H ≤ x.slowEuler f χ) :
    H+x.ts-f*x.ell ≤ max 0 χ := by
  by_cases l : 0 < H
  · obtain ⟨p,_,n,_,r,c,y⟩ := h l
    by_cases m : a = .middle
    · subst a
      by_cases w : x.k^2+2*x.k*x.height < x.slowSquare f χ
      · have g := u rfl w
        rw [Site.slowEuler] at g
        exact le_trans (by linarith only [g]) (le_max_right _ _)
      have g := middle_budget b s r p (c.trans (le_of_not_gt w))
      exact le_trans (by linarith only [y,g]) (le_max_left _ _)
    have g := side_budget b.box (d m) r c
    exact le_trans (by linarith only [y,g]) (le_max_left _ _)
  exact le_trans (by linarith only [allowance b,le_of_not_gt l]) (le_max_left _ _)

theorem direct {F H : ℝ} (b : Level a x f) (s : x.s-f < 1.31)
    (d : a ≠ .middle → χ < -0.014*x.M)
    (v : Site.Removes F (x.ell-4) (3*(x.s-14)) (2*x.fastSquare f χ))
    (h : Site.Removes H x.ell x.height (x.slowSquare f χ))
    (u : a = .middle → x.k^2+2*x.k*x.height < x.slowSquare f χ → H ≤ x.slowEuler f χ) :
    max F (H+x.ts-f*x.ell) ≤ max 0 χ := by
  refine max_le (le_trans ?_ (le_max_left 0 χ)) (remove_slow b s d h u)
  exact le_of_not_gt (fun k => by linarith only [(v k).1,b.box.height.2])

end Absolute
end

end
end EPI.Mixed.Effective
