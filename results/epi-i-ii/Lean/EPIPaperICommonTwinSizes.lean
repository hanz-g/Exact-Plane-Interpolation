import EPIPaperICommonTwinOriginal
import EPIPaperICommonCapRemoval

/-! Last restriction estimates on both lifts, with the signed large-square alternative. -/

namespace EPI.Mixed.Effective.Twin
noncomputable section
set_option autoImplicit false
open EPI.Tail Finset
variable {g : Strip} {x y : Site} {i l : ℤ} {r : Bool} {f χ H W z : ℝ} {P : Powers}


section
/-! Threshold failures have small height unless the residue is large and positive. Such residues have height below 39 by construction. -/
variable {p n U k : ℝ}

theorem height_bound (b : Rectangle x) (k : |x.k| ≤ 38)
    (v : W ≤ 0.000001807*x.M^2) (a : 0 ≤ x.height)
    (e : 2*x.ell*(x.s-3) = U+W) (u : U ≤ x.k^2+2*|x.k| * x.height) :
    x.height ≤ 0.035*x.ell := by
  have q := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs] at q
  have h : 2*(x.ell-114)*x.height ≤ 3*(38^2+W) := by
    have d : x.height = 3*(x.s-3) := rfl
    have y := mul_le_mul_of_nonneg_right k a
    have t : 2*x.ell*x.height = 3*(U+W) := by rw [d]; linarith only [e]
    linarith only [q,u,y,t]
  have m : 0 < x.M := by linarith only [b.scale]
  have z := pow_le_pow_left₀ (by positivity) b.size.ell.1.le 2
  have l := b.room.1
  have s : 17800*x.ell ≤ x.ell^2 := by
    linarith only [mul_le_mul_of_nonneg_right l.le b.pos.le,show x.ell*x.ell=x.ell^2 by ring]
  apply (mul_le_mul_iff_right₀ (show 0 < x.ell-114 by linarith only [l])).mp
  linarith only [h,z,l,v,s]

theorem last_restriction (b : Rectangle x)
    (big : 38 < x.k → x.s < 16)
    (v : W ≤ 0.000001807*x.M^2) (a : 0 ≤ x.height)
    (e : 2*x.ell*(x.s-3)=U+W) (u : U ≤ x.k^2+2*|x.k| * x.height)
    (d : 3*n ≤ x.ell) (y : 2*n*x.height ≤ U) (c : H ≤ (n+1)*(x.height+1)) :
    H < 1.41*x.ell := by
  have l := b.room.1
  have cost (h : ℝ) (r : |x.k| ≤ h) : 2*n*x.height ≤ h^2+2*h*x.height := by
    have z := pow_le_pow_left₀ (abs_nonneg _) r 2
    rw [sq_abs] at z
    linarith only [z,u,y,mul_le_mul_of_nonneg_right r a]
  rcases lt_or_ge 38 x.k with z|z
  · have t : x.height < 39 := by rw [Site.height];linarith only [big z]
    have r : |x.k| ≤ 75 := abs_le.mpr ⟨by linarith only [z],b.residue.2⟩
    linarith only [l,d,c,t,cost 75 r]
  have r : |x.k| ≤ 38 := abs_le.mpr ⟨b.residue.1,z⟩
  have w := cost 38 r
  rcases le_or_gt x.height 24 with t|t
  · linarith only [l,d,c,t,w]
  have f : n ≤ 69 := by
    by_contra! j
    linarith only [w,t,mul_pos (sub_pos.mpr j) (sub_pos.mpr t),j]
  linarith only [l,f,c,w,height_bound b r v a e u]
end

section
/-! Uniform real bounds for both residuals for all retained heights, with a signed adjoint test for the large square. -/
open Site

theorem fast_bound (b : Rectangle x) (t : f ≤ 5.63)
    (u : Removes H (x.ell-4) (3*(x.s-14)) (2*x.fastSquare f χ)) :
    H ≤ max 0 χ := by
  by_cases p : 0 < H
  · obtain ⟨_,_,n,_,a,z,y⟩ := u p
    rw [fastSquare] at z
    have c : (x.k-11)*(x.k-10)/2 ≤ 2080 := by
      have k := b.residue
      linarith only [mul_nonneg (sub_nonneg.mpr k.1) (sub_nonneg.mpr k.2),k.2]
    apply le_trans _ (le_max_right 0 χ)
    linarith only [a,z,y,c,b.size.top,b.size.small.2,b.room.1,mul_le_mul_of_nonneg_right t b.pos.le]
  exact (le_of_not_gt p).trans (le_max_left _ _)

theorem slow_bound (b : Rectangle x) (big : 38 < x.k → x.s < 16) (p : 4.46 < f)
    (v : W ≤ 0.000001807*x.M^2) (e : 2*x.ell*(x.s-3) = x.slowSquare f χ+W)
    (u : Removes H x.ell x.height (x.slowSquare f χ))
    (t : x.k^2+2*|x.k| * x.height < x.slowSquare f χ → H ≤ x.slowEuler f χ) :
    H+x.ts-f*x.ell ≤ max 0 χ := by
  have g : 1.45*x.ell < f*x.ell-x.ts := by
    rw [Site.ts]
    linarith only [mul_lt_mul_of_pos_right p b.pos,b.room.1,b.residue.1]
  rcases lt_or_ge 0 H with a|a
  · obtain ⟨d,_,n,_,l,q,r⟩ := u a
    rcases lt_or_ge (x.k^2+2*|x.k| * x.height) (x.slowSquare f χ) with w|w
    · have y := t w
      rw [slowEuler] at y
      linarith only [y,le_max_right (0:ℝ) χ]
    linarith only [last_restriction b big v d e w l q r,g,b.pos,le_max_left (0:ℝ) χ]
  linarith only [a,b.pos,g,le_max_left (0:ℝ) χ]

theorem both_bounds {F : ℝ} (b : Rectangle x) (big : 38 < x.k → x.s < 16)
    (p : 4.46 < f) (m : f ≤ 5.63) (v : W ≤ 0.000001807*x.M^2)
    (e : 2*x.ell*(x.s-3) = x.slowSquare f χ+W)
    (u : Removes F (x.ell-4) (3*(x.s-14)) (2*x.fastSquare f χ))
    (r : Removes H x.ell x.height (x.slowSquare f χ))
    (t : x.k^2+2*|x.k| * x.height < x.slowSquare f χ → H ≤ x.slowEuler f χ) :
    max F (H+x.ts-f*x.ell) ≤ max 0 χ :=
  max_le (fast_bound b m u) (slow_bound b big p v e r t)
end

end
end EPI.Mixed.Effective.Twin
