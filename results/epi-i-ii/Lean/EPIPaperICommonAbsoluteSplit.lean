import EPIPaperICommonAbsoluteSpeed

/-! One rational speed gives the two strict integral deficits in the absolute strip -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! The actual rational contact and the signed error of the short blocks -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

theorem Speed.contact (h : Exact x y P) {z : ℚ} (n : Speed a x f z) (w : P.b.toNat < z.den) :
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
  have v : 2.435 < x.a*x.sigma z := by nlinarith only [a,t.1]
  linarith only [v,g.2,congrArg (x.a * ·) p.slope]


theorem Speed.share {z : ℝ} (h : Exact x y P) (n : Speed a x f z) :
    Numeric.Share x z ((y.ef P z:ℝ)/x.a) := by
  have t : 9000 < P.b := by
    exact_mod_cast (show (9000:ℝ) < P.b by rw [← h.slow]; linarith only [n.box.room.2.2])
  have s : 3700 < P.a := by
    exact_mod_cast (show (3700:ℝ) < P.a by rw [← h.fast]; linarith only [n.box.room.2.1])
  obtain ⟨u,v⟩ := n.zone.2.2.2
  refine ⟨discrepancy P.b.toNat z,ten_centers (by omega) u.le v.le,?_⟩
  have p : 0 < x.ratio := by linarith only [n.box.ratio.1]
  rw [h.fast,y.fast_identity _ _ (by omega) (by omega),h.ratio,h.delta,Site.sigma]
  field_simp
  ring

end Absolute
end

section
/-! Split the full deficit within the two integer capacities -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

variable {z ε F : ℝ}
def loCost (T t : ℝ) := 1.5-T-t*(1+1/2.37)/2-2.435*0.0325
def hiCost (T s : ℝ) := 1.5-T+0.00000001-s*(1+1/2.435)/2+2.435*0.0325

theorem Speed.fraction (n : Speed a x f z) {s t : ℝ}
    (p : 0 ≤ s) (a : s < x.sigma z) (b : x.sigma z < t)
    (r : |ε| ≤ 0.0325)
    (e : F=1.5-x.delta z-x.sigma z*(1+1/x.ratio)/2-x.ratio*ε) :
    loCost (Row.all.target f) t < F ∧ F < hiCost (Row.all.target f) s := by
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
  have d : s*(1+1/2.435) < x.sigma z*(1+1/x.ratio) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right h _) p).trans_lt
      (mul_lt_mul_of_pos_right a w)
  obtain ⟨y,q⟩ := abs_le.mp r
  unfold loCost hiCost
  constructor
  · linarith only [e,m,n.loss.2,mul_le_mul_of_nonneg_left q g.le,u]
  linarith only [e,d,n.loss.1,mul_le_mul_of_nonneg_left y g.le,u]


theorem Speed.shares (n : Speed a x f z) (v : Numeric.Share x z F)
    {T g u : ℝ} (d : Row.all.target f = T)
    (params : 0 < loCost T (1/15) ∧ hiCost T 0.0005 < 1)
    (maxi : hiCost T 0.0005*4.45 < g)
    (mini : u < loCost T (1/15)*4.10+3-55/1374) :
    Numeric.Covers x F g u := by
  obtain ⟨ε,r,b⟩ := v.value
  have a := n.fraction (by norm_num : (0:ℝ) ≤ 0.0005) n.sigma.1 n.sigma.2 r b
  rw [d] at a
  obtain ⟨i,w⟩ := params
  have e : 0 < x.ell := by linarith only [n.box.room.1]
  have p : 0 < x.a := by linarith only [n.box.room.2.1]
  have t1 := i.trans a.1
  have kr : x.k ≤ (55/1374)*x.ell := by
    linarith only [n.box.index_bounds.2,n.box.room.1]
  refine ⟨t1,a.2.trans w,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right a.2 p,
      mul_lt_mul_of_pos_left n.box.width.relative.2.1 (t1.trans a.2),
      mul_lt_mul_of_pos_right maxi e]
  unfold Site.ts
  linarith only [kr,mul_lt_mul_of_pos_left n.box.width.relative.1 i,mul_lt_mul_of_pos_right a.1 p,
    mul_lt_mul_of_pos_right mini e]

end Absolute
end

section
/-! Both deficits are strictly positive, and smaller than the respective test lengths -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

variable {F z : ℝ}

theorem Speed.room (n : Speed a x f z) (v : Numeric.Share x z F) :
    0 < F ∧ F < 1 ∧ F*x.a < f*x.ell ∧ f*x.ell < F*x.a+x.ts := by
  have p : 0 < x.ell := by linarith only [n.box.room.1]
  rcases le_or_gt f 4 with d|d
  · have q : Numeric.Covers x F 3.30 5.15 := by
      apply n.shares v (show Row.all.target f = 0.838 by simp [Row.target,d])
      all_goals norm_num [loCost,hiCost]
    exact q.split p (by linarith only [n.floor]) (by linarith only [d])
  have q : Numeric.Covers x F 3.73 5.55 := by
    apply n.shares v (show Row.all.target f = 0.741 by simp [Row.target,d.not_ge])
    all_goals norm_num [loCost,hiCost]
  exact q.split p (by linarith only [d]) (by linarith only [n.top])

theorem Speed.split (h : Exact x y P) (n : Speed a x f z)
    (eq : y.deficit P = f*x.ell) :
    0 < y.ef P z ∧ y.ef P z < P.a ∧ 0 < y.es P z ∧ (y.es P z:ℝ) < x.ts := by
  obtain ⟨p,q,u,v⟩ := n.room (n.share h)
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

end Absolute
end

end
end EPI.Mixed.Effective
