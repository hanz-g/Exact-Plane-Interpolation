import EPIPaperICommonEffectiveSpeeds

/-! One rational speed and a simultaneous split of both integral deficits -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! The signed floor error controls the fast fraction on each of the three angular boxes -/
namespace Numeric
variable {j : Row} {x : Site} {f z ε F : ℝ}

def loCost (T t : ℝ) := 1.5-T-t*(1+1/2.37)/2-2.412*0.0325
def hiCost (T s : ℝ) := 1.5-T+0.00000001-s*(1+1/2.412)/2+2.412*0.0325

theorem fraction (n : Numeric j x f z) {s t : ℝ}
    (p : 0 ≤ s) (a : s < x.sigma z) (b : x.sigma z < t)
    (r : |ε| ≤ 0.0325)
    (e : F=1.5-x.delta z-x.sigma z*(1+1/x.ratio)/2-x.ratio*ε) :
    loCost (j.target f) t < F ∧ F < hiCost (j.target f) s := by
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

end Numeric
end

section
/-! Pass from a fraction of a to the lower and upper shares in units of ell -/
namespace Numeric
variable {j : Row} {x : Site} {f z ε F : ℝ}

structure Share (x : Site) (z F : ℝ) : Prop where
  value : ∃ ε : ℝ, |ε| ≤ 0.0325 ∧
    F=1.5-x.delta z-x.sigma z*(1+1/x.ratio)/2-x.ratio*ε

def Covers (x : Site) (F g u : ℝ) : Prop :=
  0 < F ∧ F < 1 ∧ F*x.a < g*x.ell ∧ u*x.ell < F*x.a+x.ts

theorem shares (n : Numeric j x f z) (v : Share x z F)
    {A s t K T g u : ℝ} (y : Envelope x A s t) (k : x.k ≤ K)
    (d : j.target f = T)
    (params : 0 ≤ s ∧ 0 < loCost T t ∧ hiCost T s < 1 ∧ 0 ≤ K)
    (maxi : hiCost T s*4.31 < g)
    (mini : u < loCost T t*A+3-K/j.L) :
    Covers x F g u := by
  obtain ⟨ε,r,b⟩ := v.value
  have h := n.envelope y
  have a := n.fraction params.1 h.1 h.2.1 r b
  rw [d] at a
  obtain ⟨_,i,w,k0⟩ := params
  have m := n.box.large
  have e : 0 < x.ell := by linarith only [m.2.1]
  have p : 0 < x.a := by linarith only [m.2.2.1]
  have l : 0 < j.L := by cases j <;> norm_num [Row.L]
  have t1 := i.trans a.1
  have kr : x.k ≤ (K/j.L)*x.ell := by
    have t2 := mul_le_mul_of_nonneg_left m.1.le (div_nonneg k0 l.le)
    rw [div_mul_cancel₀ _ l.ne'] at t2
    exact k.trans t2
  refine ⟨t1,a.2.trans w,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right a.2 p,
      mul_lt_mul_of_pos_left n.box.size.relative.1 (t1.trans a.2),
      mul_lt_mul_of_pos_right maxi e]
  unfold Site.ts
  linarith only [kr,mul_lt_mul_of_pos_left y.lower i,mul_lt_mul_of_pos_right a.1 p,
    mul_lt_mul_of_pos_right mini e]

end Numeric
end

section
/-! All ten strict endpoints in the enlarged angular-cap deficit table -/
namespace Numeric
variable {j : Row} {x : Site} {f z ε F : ℝ}

theorem small_cost (n : Numeric .all x f z) (v : Share x z F) (d : f ≤ 4) :
    Covers x F 3.115 5.17 := by
  apply n.shares v n.uniform n.box.residue.2 (show Row.all.target f = 0.838 by
    simp [Row.target,d])
  all_goals norm_num [loCost,hiCost,Row.L]

theorem common_cost (n : Numeric .all x f z) (v : Share x z F) (d : 4 < f) :
    Covers x F 3.533 5.57 := by
  apply n.shares v n.uniform n.box.residue.2 (show Row.all.target f = 0.741 by
    simp [Row.target,d.not_ge])
  all_goals norm_num [loCost,hiCost,Row.L]

theorem fine_cost (n : Numeric .all x f z) (v : Share x z F) (d : 4 < f)
    (k : x.k ≤ 12) : Covers x F 3.533 5.66 := by
  apply n.shares v (n.box.fine k) k (show Row.all.target f = 0.741 by
    simp [Row.target,d.not_ge])
  all_goals norm_num [loCost,hiCost,Row.L]

theorem pos_cost (n : Numeric .all x f z) (v : Share x z F) (d : 4 < f)
    (k : x.k ≤ 12) (s : 0 ≤ x.s) : Covers x F 3.533 5.71 := by
  apply n.shares v (n.box.positive k s) k (show Row.all.target f = 0.741 by
    simp [Row.target,d.not_ge])
  all_goals norm_num [loCost,hiCost,Row.L]

theorem large_cost (n : Numeric .large x f z) (v : Share x z F) :
    Covers x F 3.585 5.66 := by
  apply n.shares v n.box.high n.box.residue.2 (show Row.large.target f = 0.741 by
    simp [Row.target])
  all_goals norm_num [loCost,hiCost,Row.L]

end Numeric
end

section
/-! One speed separates the two integral losses with the original signed Euler convention -/
def Row.floor0 : Row → ℝ
  | .all => 3.13
  | .large => 4.30

def Row.floor1 : Row → ℝ
  | .all => 3.93
  | .large => 4.47

structure Crossed (j : Row) (x : Site) (f : ℝ) : Prop where
  lower : j.floor0 < f
  higher : 3 ≤ x.s → j.floor1 < f
  upper : f ≤ j.cap x.s x.k

variable {j : Row} {x : Site} {f z F : ℝ}

theorem Crossed.interval (h : Crossed j x f) : 3 < f ∧ f ≤ 5.70 := by
  have a := h.lower
  have b := h.upper
  cases j <;> simp only [Row.floor0,Row.cap] at a b <;>
    split_ifs at b <;> norm_num at b <;> constructor <;> linarith only [a,b]

namespace Numeric

theorem Covers.split {g u : ℝ} (h : Covers x F g u)
    (v : 0 < x.ell) (p : g < f) (q : f < u) :
    0 < F ∧ F < 1 ∧ F*x.a < f*x.ell ∧ f*x.ell < F*x.a+x.ts :=
  ⟨h.1,h.2.1,h.2.2.1.trans (mul_lt_mul_of_pos_right p v),
    (mul_lt_mul_of_pos_right q v).trans h.2.2.2⟩

theorem room (n : Numeric j x f z) (v : Share x z F) (h : Crossed j x f) :
    0 < F ∧ F < 1 ∧ F*x.a < f*x.ell ∧ f*x.ell < F*x.a+x.ts := by
  have y : 0 < x.ell := by linarith only [n.box.large.2.1]
  have l := h.lower
  have r := h.upper
  cases j with
  | large =>
    norm_num [Row.floor0,Row.cap] at l r
    exact (n.large_cost v).split y (by linarith only [l]) (by linarith only [r])
  | all =>
    norm_num [Row.floor0] at l
    rcases le_or_gt f 4 with d|d
    · exact (n.small_cost v d).split y (by linarith only [l]) (by linarith only [d])
    by_cases k : 12 < x.k
    · simp [Row.cap,k] at r
      exact (n.common_cost v d).split y (by linarith only [d]) (by linarith only [r])
    by_cases s : x.s < 0
    · simp [Row.cap,k,s] at r
      exact (n.fine_cost v d (le_of_not_gt k)).split y (by linarith only [d]) (by linarith only [r])
    exact (n.pos_cost v d (le_of_not_gt k) (le_of_not_gt s)).split y
      (by linarith only [d]) (by linarith only [h.interval.2])

end Numeric
end

section
/-! A single choice of rational speed satisfies all strict inequalities in the linked comparison -/
structure Exact (x : Site) (y : Data) (P : Powers) : Prop where
  fast : x.a=P.a
  slow : x.b=P.b
  kd : x.N=y.k
  marked : x.e=y.e
  rest : x.old=y.x

namespace Exact
variable {x : Site} {y : Data} {P : Powers} {j : Row} {f : ℝ}

theorem ratio (h : Exact x y P) : P.ratio = x.ratio := by
  rw [Site.ratio,h.fast,h.slow]; rfl

theorem delta (h : Exact x y P) (z : ℝ) : y.nominal P z = x.delta z := by
  rw [Data.nominal,h.ratio,Site.delta,h.fast,h.marked]

theorem choose (h : Exact x y P) (p : Box j x) (q : j.keep x.s x.k)
    (f : ℝ) (N : ℕ) : ∃ z : ℚ, N < z.den ∧ Numeric j x f z := by
  have a : 1 < (P.a:ℝ) := by rw [← h.fast]; linarith only [p.large.2.2.1]
  have g := p.ratio
  rw [← h.ratio] at g
  obtain ⟨z,v,_,_,r,t⟩ := realize y P a g.1.le g.2.le (j.target f) N
  exact ⟨z,v,p,q,by rw [← h.delta]; exact ⟨r,t⟩⟩

theorem contact (h : Exact x y P) {z : ℚ} (n : Numeric j x f z) (w : P.b.toNat < z.den) :
    Contact P z := by
  have a := n.box.large.2.2.1
  have b := n.box.large.2.2.2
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

end Exact
end

section
/-! Separate the two integral defects on one predetermined lattice point -/
namespace Exact
variable {x : Site} {y : Data} {P : Powers} {j : Row} {f z : ℝ}

theorem share (h : Exact x y P) (n : Numeric j x f z) :
    Numeric.Share x z ((y.ef P z:ℝ)/x.a) := by
  have t : 9000 < P.b := by
    exact_mod_cast (show (9000:ℝ) < P.b by rw [← h.slow]; exact n.box.large.2.2.2)
  have s : 3700 < P.a := by
    exact_mod_cast (show (3700:ℝ) < P.a by rw [← h.fast]; exact n.box.large.2.2.1)
  obtain ⟨u,v⟩ := n.zone.2.2.2
  refine ⟨discrepancy P.b.toNat z,ten_centers (by omega) u.le v.le,?_⟩
  have p : 0 < x.ratio := by linarith only [n.box.ratio.1]
  rw [h.fast,y.fast_identity _ _ (by omega) (by omega),h.ratio,h.delta,Site.sigma]
  field_simp
  ring

theorem split (h : Exact x y P) (n : Numeric j x f z) (c : Crossed j x f)
    (eq : y.deficit P = f*x.ell) :
    0 < y.ef P z ∧ y.ef P z < P.a ∧ 0 < y.es P z ∧ (y.es P z:ℝ) < x.ts := by
  obtain ⟨p,q,u,v⟩ := n.room (h.share n) c
  have a : 0 < x.a := by linarith only [n.box.large.2.2.1]
  rw [div_mul_cancel₀ _ a.ne'] at u v
  have e := (y.split P z).trans eq
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < y.ef P z by linarith only [(lt_div_iff₀ a).mp p])
  · have r := (div_lt_iff₀ a).mp q
    rw [h.fast,one_mul] at r
    exact_mod_cast r
  · exact_mod_cast (show (0:ℝ) < y.es P z by linarith only [e,u])
  linarith only [e,v]

end Exact
end

end
end EPI.Mixed.Effective
