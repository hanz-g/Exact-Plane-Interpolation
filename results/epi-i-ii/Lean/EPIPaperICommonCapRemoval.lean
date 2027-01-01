import EPIPaperICommonCapExtra

/-! Rank bounds by successive restrictions in both angular caps -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! Dimension loss when removing one fixed integral null curve repeatedly -/
namespace Site
variable {j : Row} {x : Site} {f χ H W : ℝ}

/-- If the system is nonempty, n copies can be removed up to the last nonempty system.
The loss estimate includes the last restriction. -/
def Removes (H L p U : ℝ) : Prop :=
  0 < H → 0 ≤ p ∧ (p ≤ 2 ∨ 3 ≤ p) ∧
    ∃ n : ℝ, 0 ≤ n ∧ 3*n ≤ L ∧ 2*n*p ≤ U ∧ H ≤ (n+1)*(p+1)

def height (x : Site) := 3*(x.s-3)

theorem remove_fast (b : Box j x) (t : Crossed j x f)
    (h : Removes H (x.ell-4) (3*(x.s-14)) (2*x.fastSquare f χ)) :
    H ≤ max 0 χ := by
  by_cases g : 0 < H
  · obtain ⟨_,_,n,_,a,z,y⟩ := h g
    rw [fastSquare] at z
    have e := b.large.2.1
    have u := mul_le_mul_of_nonneg_right t.interval.2 (by linarith only [e] : 0 ≤ x.ell)
    apply le_trans _ (le_max_right 0 χ)
    linarith only [a,z,y,u,b.size.top,b.size.small.2,e,(costs b).1]
  exact (le_of_not_gt g).trans (le_max_left _ _)

structure Fails (x : Site) (f χ W : ℝ) : Prop where
  nonneg : 0 ≤ x.height
  identity : 2*x.ell*(x.s-3)=x.slowSquare f χ+W
  threshold : x.slowSquare f χ ≤ x.k^2+2*x.k*x.height

theorem fail_bound (h : Box j x) (t : Fails x f χ W) :
    2*(x.ell-111)*x.height ≤ 3*(x.k^2+W) := by
  have p := t.nonneg
  have a := mul_le_mul_of_nonneg_right h.residue.2 p
  have e : 2*x.ell*x.height=3*(x.slowSquare f χ+W) := by
    unfold height
    linarith only [t.identity]
  linarith only [e,t.threshold,a]

theorem variance_cost (b : Box j x) (v : W ≤ j.v*x.M^2) :
    0.0089^2*W ≤ j.v*x.ell^2 := by
  have p : 0 < x.M := by
    have a := b.scale
    cases j <;> norm_num [Row.mean] at a <;> linarith only [a]
  have u := pow_lt_pow_left₀ b.size.ell.1 (by positivity) (by decide : (2:ℕ)≠0)
  linarith only [v,mul_lt_mul_of_pos_left u j.parameters.2.1]
end Site
end

section
/-! If the translated adjoint fails then the restriction order is small -/
namespace Site
variable {j : Row} {x : Site} {f χ H W : ℝ}

def heightRatio : Row → ℝ
  | .all => 0.003
  | .large => 0.036

theorem Fails.relative (t : Fails x f χ W) (b : Box j x) (v : W ≤ j.v*x.M^2) :
    x.height ≤ heightRatio j*x.ell := by
  have u := pow_le_pow_left₀ b.residue.1 b.residue.2 2
  have l := pow_lt_pow_left₀ b.large.1 (by cases j <;> norm_num [Row.L])
    (by decide : (2:ℕ)≠0)
  have a : coefficient j*x.ell ≤ x.ell-111 := by
    have r := b.large.1
    cases j <;> norm_num [coefficient,Row.L] at r ⊢ <;> linarith only [r]
  have e := mul_le_mul_of_nonneg_right a t.nonneg
  have w := variance_cost b v
  have y := fail_bound b t
  apply (mul_le_mul_iff_left₀ (by linarith only [b.large.2.1] : 0 < x.ell)).mp
  cases j <;> simp only [Row.L,Row.v,coefficient,heightRatio] at l w e ⊢
  all_goals linarith only [l,w,e,u,y]

theorem Fails.two (t : Fails x f χ W) (b : Box .all x)
    (v : W ≤ Row.all.v*x.M^2) (a : x.ell ≤ 1200)
    (e : x.height ≤ 2 ∨ 3 ≤ x.height) : x.height ≤ 2 := by
  rcases e with y|y
  · exact y
  have h := b.large.2.1
  have u := pow_le_pow_left₀ b.residue.1 b.residue.2 2
  have w := variance_cost b v
  have q := pow_le_pow_left₀ (by linarith only [h]) a 2
  have r := mul_le_mul_of_nonneg_left y (by linarith only [h] : 0 ≤ x.ell-111)
  simp only [Row.v] at w
  linarith only [h,w,u,q,r,fail_bound b t]

theorem Fails.cost (t : Fails x f χ W) {a n : ℝ}
    (v : 0 ≤ x.k) (b : x.k ≤ a) (l : 2*n*x.height ≤ x.slowSquare f χ) :
    2*n*x.height ≤ a^2+2*a*x.height := by
  linarith only [l,t.threshold,pow_le_pow_left₀ v b 2,mul_le_mul_of_nonneg_right b t.nonneg]
end Site
end

section
/-! Use the extra crossing margin exactly when large residues make removal expensive -/
namespace Site
variable {j : Row} {x : Site} {f χ H W : ℝ}

theorem Fails.small (t : Fails x f χ W) (b : Box j x) (v : W ≤ j.v*x.M^2)
    (u : Crossed j x f) {n : ℝ} (c : 3*n ≤ x.ell)
    (q : 2*n*x.height ≤ x.slowSquare f χ) (k : x.k ≤ 25) :
    (n+1)*(x.height+1) < f*x.ell-x.ts := by
  have a := t.cost b.residue.1 k q
  have l := b.large.1
  have m := t.nonneg
  have e := mul_lt_mul_of_pos_right
    (u.higher (by unfold height at m; linarith only [m]))
    (by linarith only [b.large.2.1] : 0 < x.ell)
  have p := t.relative b v
  rw [ts]
  cases j <;> simp only [Row.L,Row.floor1,heightRatio] at l p e
  all_goals linarith only [c,a,l,p,e,b.residue.1]

theorem Fails.row_one (t : Fails x f χ W) (b : Box .all x) (v : W ≤ Row.all.v*x.M^2)
    (e : x.height ≤ 2 ∨ 3 ≤ x.height) {n : ℝ} (a : 0 ≤ n) (c : 3*n ≤ x.ell)
    (q : 2*n*x.height ≤ x.slowSquare f χ) :
    (n+1)*(x.height+1) < 1.70*x.ell+16*(x.s-3)-616 := by
  have l := b.large.2.1
  have p := t.nonneg
  have y : 0 ≤ x.s-3 := by unfold height at p; linarith only [p]
  rcases le_or_gt x.ell 1200 with k|k
  · have r := mul_le_mul_of_nonneg_left (t.two b v k e) a
    linarith only [r,c,l,y,t.two b v k e]
  have w := t.relative b v
  unfold heightRatio at w
  linarith only [t.cost b.residue.1 b.residue.2 q,y,c,k,w]

theorem Fails.row_two (t : Fails x f χ W) (b : Box .large x) (v : W ≤ Row.large.v*x.M^2)
    {n : ℝ} (c : 3*n ≤ x.ell) (q : 2*n*x.height ≤ x.slowSquare f χ) :
    (n+1)*(x.height+1) < 1.63*x.ell+16*(x.s-3)-616 := by
  have l : 4450 < x.ell := b.large.1
  have u := t.cost b.residue.1 b.residue.2 q
  have w : x.height ≤ 0.036*x.ell := t.relative b v
  have y : x.height=3*(x.s-3) := rfl
  rcases le_or_gt x.height 16 with a|a
  · linarith only [l,u,y,c,a,t.nonneg]
  have z : n ≤ 80 := by
    by_contra! p
    linarith only [u,a,mul_lt_mul_of_pos_right p (by linarith only [a] : 0 < x.height)]
  linarith only [l,u,w,y,z]
end Site
end

section
/-! No moving-part or irreducibility hypothesis on either residual system -/
namespace Site
variable {j : Row} {x : Site} {f χ H W : ℝ}

theorem remove_slow (b : Box j x) (t : Crossed j x f) (e : Extra j x f)
    (v : W ≤ j.v*x.M^2) (eq : 2*x.ell*(x.s-3)=x.slowSquare f χ+W)
    (h : Removes H x.ell x.height (x.slowSquare f χ))
    (a : x.k^2+2*x.k*x.height < x.slowSquare f χ → H ≤ x.slowEuler f χ) :
    H+x.ts-f*x.ell ≤ max 0 χ := by
  by_cases w : x.k^2+2*x.k*x.height < x.slowSquare f χ
  · have y := a w
    rw [slowEuler] at y
    exact le_trans (by linarith only [y]) (le_max_right _ _)
  refine le_trans ?_ (le_max_left 0 χ)
  by_cases g : 0 < H
  · obtain ⟨p,r,n,d,c,q,k⟩ := h g
    have z : Fails x f χ W := ⟨p,eq,le_of_not_gt w⟩
    have u : (n+1)*(x.height+1) < f*x.ell-x.ts := by
      rcases le_total x.k 25 with i|i
      · exact z.small b v t c q i
      refine lt_trans ?_ (e (by unfold height at p; linarith only [p]) i)
      cases j
      · exact z.row_one b v r d c q
      exact z.row_two b v c q
    linarith only [k,u]
  linarith only [le_of_not_gt g,slow_margin b t]

theorem direct {F : ℝ} (b : Box j x) (t : Crossed j x f) (e : Extra j x f)
    (v : W ≤ j.v*x.M^2) (eq : 2*x.ell*(x.s-3)=x.slowSquare f χ+W)
    (u : Removes F (x.ell-4) (3*(x.s-14)) (2*x.fastSquare f χ))
    (h : Removes H x.ell x.height (x.slowSquare f χ))
    (a : x.k^2+2*x.k*x.height < x.slowSquare f χ → H ≤ x.slowEuler f χ) :
    max F (H+x.ts-f*x.ell) ≤ max 0 χ :=
  max_le (remove_fast b t u) (remove_slow b t e v eq h a)
end Site
end

end
end EPI.Mixed.Effective
