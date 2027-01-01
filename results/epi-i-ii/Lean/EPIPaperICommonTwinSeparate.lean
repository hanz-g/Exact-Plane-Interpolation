import EPIPaperICommonTwinRepresentatives

/-! The first crossing on each lift gives two disjoint pairs of heights for the period test. -/

namespace EPI.Mixed.Effective.Twin
noncomputable section
set_option autoImplicit false
open EPI.Tail Finset
variable {g : Strip} {x y : Site} {i l : ℤ} {r : Bool} {f χ H W z : ℝ} {P : Powers}


section
/-! The first excess in either row admits a predecessor in the same strip, even if the residue changes sign. -/
def q (r : Bool) (g : Strip) (i : ℤ) :=
  (g.A+J (site r g i).k)/(site r g i).ell

def score (r : Bool) (g : Strip) (i : ℤ) := (site r g i).s-q r g i

theorem Range.q_bound (h : Range g) (w : g.InRange .large i) (r : Bool) :
    -29 < q r g i ∧ q r g i < 30+0.000102*g.M := by
  have v := h.box w r
  have p : 0.0089*g.M < (site r g i).ell := v.size.ell.1
  have y := h.band.euler
  simp only [Row.v] at y
  have m : 0 < g.M := by linarith only [h.scale]
  have b : 0.000001807*g.M^2/2 < 0.000102*g.M*(site r g i).ell := by
    linarith only [mul_lt_mul_of_pos_left p m,sq_pos_of_pos m]
  have a := triangle r g i
  rw [q,lt_div_iff₀ v.pos,div_lt_iff₀ v.pos]
  constructor <;> linarith only [y.1,y.2,p,a.1,a.2,v.room.1,b,m]

def Excess (r : Bool) (g : Strip) (i : ℤ) :=
  g.InRange .large i ∧ 5.63 < score r g i

theorem Range.last (h : Range g) (r : Bool) : ∃ i, Excess r g i := by
  let i := ⌊37+0.000102*g.M-g.start⌋
  have b : (i:ℝ) ≤ 37+0.000102*g.M-g.start := Int.floor_le _
  have t : 37+0.000102*g.M-g.start < (i:ℝ)+1 := Int.lt_floor_add_one _
  have l : 36+0.000102*g.M < (g.site i).s := by rw [Strip.linear]; linarith only [t]
  have w : g.InRange .large i := by
    refine ⟨by linarith only [h.scale,l],?_⟩
    rw [Strip.linear,Row.B]
    linarith only [b]
  refine ⟨i,w,?_⟩
  change 5.63 < (g.site i).s-q r g i
  linarith only [l,(h.q_bound w r).2]

theorem Range.cross (h : Range g) (r : Bool) :
    ∃ i, g.InRange .large i ∧ score r g i ≤ 5.63 ∧ Excess r g (i+1) := by
  have b : ∃ k, ∀ i, Excess r g i → k ≤ i := by
    refine ⟨⌈-28-g.start⌉,fun l v => Int.ceil_le.mpr ?_⟩
    have a := v.1.1
    rw [Strip.linear] at a
    linarith only [a]
  obtain ⟨i,v,m⟩ := Int.exists_least_of_bdd b (h.last r)
  have z : -26 < (g.site i).s := by
    have p : 5.63 < (g.site i).s-q r g i := v.2
    linarith only [(h.q_bound v.1 r).1,p]
  have u := v.1.2
  have w : g.InRange .large (i-1) := by
    unfold Strip.InRange
    simp only [Strip.linear,Int.cast_sub,Int.cast_one] at z u ⊢
    constructor <;> linarith only [z,u]
  refine ⟨i-1,w,le_of_not_gt (fun a => ?_),by rwa [sub_add_cancel]⟩
  have := m (i-1) ⟨w,a⟩
  omega
end

section
/-! At the sign change the decrease of the denominator helps because the first ceiling has not yet been exceeded. -/
theorem move (r : Bool) (g : Strip) (i : ℤ) :
    (site r g (i+1)).s = (site r g i).s+1 ∧
    ((site r g (i+1)).k=(site r g i).k+13 ∨
      (site r g (i+1)).k=(site r g i).k-25 ∨
      (15 ≤ (site r g i).s ∧ (site r g (i+1)).k < (site r g i).k)) := by
  have u : (g.site (i+1)).s = (g.site i).s+1 := by
    simp only [Strip.linear,Int.cast_add,Int.cast_one,add_assoc]
  refine ⟨u,?_⟩
  have v : lift r g (i+1) = lift r g i+13 ∨ lift r g (i+1) = lift r g i-25 ∨
      (15 ≤ (g.site i).s ∧ lift r g (i+1) < lift r g i) := by
    have a := rep_unit i
    unfold lift
    split_ifs with _ b c d
    · omega
    · exact False.elim (c (by linarith only [u,b]))
    · exact Or.inr (Or.inr ⟨by linarith only [u,b],by omega⟩)
    · omega
    omega
  simp only [site]
  change (lift r g (i+1):ℝ) = lift r g i+13 ∨ (lift r g (i+1):ℝ)=lift r g i-25 ∨
      (15 ≤ (g.site i).s ∧ (lift r g (i+1):ℝ) < lift r g i)
  exact_mod_cast v

theorem difference (r : Bool) (g : Strip) (i : ℤ) (t : Bool) (l : ℤ) :
    19*((site t g l).ell-(site r g i).ell) =
      -4*((site t g l).s-(site r g i).s)+12*((site t g l).k-(site r g i).k) := by
  simp only [site,Site.ell]
  ring

theorem Range.jump (h : Range g) (v : g.InRange .large i)
    (w : g.InRange .large (i+1)) (r : Bool) :
    (score r g (i+1)-score r g i-1)*(site r g (i+1)).ell =
      q r g i*((site r g (i+1)).ell-(site r g i).ell)+J (site r g i).k-J (site r g (i+1)).k := by
  have recover (n : ℤ) (a : g.InRange .large n) :
      q r g n*(site r g n).ell=g.A+J (site r g n).k :=
    div_mul_cancel₀ _ (h.box a r).pos.ne'
  rw [score,score,(move r g i).1]
  linarith only [recover i v,recover (i+1) w]

theorem Range.small_q (h : Range g) (v : g.InRange .large i)
    (w : g.InRange .large l) (r t : Bool) :
    |q r g i| < 0.014*(site t g l).ell := by
  have p : 0.0089*g.M < (site t g l).ell := (h.box w t).size.ell.1
  have a := h.q_bound v r
  apply abs_lt.mpr
  constructor <;> linarith only [a.1,a.2,h.scale,p]
end

section
/-! Every chosen level is strictly inside the common deficit interval. At the switch only the triangular cost enters. -/
theorem Range.cost (h : Range g) (v : g.InRange .large i)
    (w : g.InRange .large (i+1)) (a : score r g i ≤ 5.63) :
    score r g (i+1)-score r g i < 1.17 := by
  have z := h.box w r
  have u := h.jump v w r
  have d := difference r g i r (i+1)
  have y := z.room.1
  have t := (h.box v r).residue
  obtain ⟨e,b|b|⟨p,b⟩⟩ := move r g i
  · have l : (site r g (i+1)).ell-(site r g i).ell = 8 := by linarith only [b,d,e]
    have c : J (site r g i).k-J (site r g (i+1)).k ≤ 403 := by
      rw [b,J,J]
      linarith only [t.1]
    rw [l] at u
    apply (mul_lt_mul_iff_left₀ z.pos).mp
    linarith only [u,y,c,(abs_lt.mp (h.small_q v w r r)).2]
  · have l : (site r g (i+1)).ell-(site r g i).ell = -16 := by linarith only [b,d,e]
    have c : J (site r g i).k-J (site r g (i+1)).k ≤ 1575 := by
      rw [b,J,J]
      linarith only [t.2]
    rw [l] at u
    apply (mul_lt_mul_iff_left₀ z.pos).mp
    linarith only [u,y,c,(h.q_bound v r).1]
  have c : 0 < q r g i := by unfold score at a; linarith only [p,a]
  have l : (site r g (i+1)).ell-(site r g i).ell < 0 := by linarith only [b,d,e]
  apply (mul_lt_mul_iff_left₀ z.pos).mp
  linarith only [u,y,mul_neg_of_pos_of_neg c l,(triangle r g i).2,(triangle r g (i+1)).1]

structure Hit (r : Bool) (g : Strip) (i : ℤ) : Prop where
  inside : g.InRange .large i
  floor : 4.46 < score r g i
  top : score r g i ≤ 5.63

theorem Range.hit (h : Range g) (r : Bool) : ∃ i, Hit r g i := by
  obtain ⟨i,v,a,w,b⟩ := h.cross r
  exact ⟨i,v,by linarith only [b,h.cost v w a],a⟩
end

section
/-! Disjoint pairs of integer heights follow from one bound on the distance of the two crossings. -/
theorem distance_aux {a b c d u v L : ℝ} (m : 17800 < L) (q₀ : |u| < 0.014*L)
    (s : |a| ≤ 1.17) (j : |b| ≤ 2850) (k : |c| ≤ 75)
    (ell : 19*d = -4*v+12*c) (t : v*L = a*L+b-u*d) : |v| < 3 := by
  have p : 0 < L := by linarith only [m]
  have y : 19*|d| ≤ 4*|v|+12*75 := by
    have w := abs_add_le (-4*v) (12*c)
    rw [← ell,abs_mul,abs_mul,abs_mul] at w
    norm_num at w
    linarith only [k,w]
  have x : |v| * L ≤ 1.17*L+2850+0.014*L*|d| := by
    have e := abs_sub (a*L+b) (u*d)
    rw [← t,abs_mul,abs_mul,abs_of_pos p] at e
    have f := abs_add_le (a*L) b
    rw [abs_mul,abs_of_pos p] at f
    linarith only [j,e,f,mul_le_mul_of_nonneg_right s p.le,
      mul_le_mul_of_nonneg_right q₀.le (abs_nonneg d)]
  apply (mul_lt_mul_iff_left₀ p).mp
  linarith only [x,m,mul_le_mul_of_nonneg_left y p.le]

theorem Range.distance (h : Range g) (p : Hit false g i) (u : Hit true g l) :
    |(l:ℝ)-i| < 3 := by
  have a : |score true g l-score false g i| ≤ 1.17 := by
    apply abs_le.mpr
    constructor <;> linarith only [p.top,u.top,p.floor,u.floor]
  have b : |J (site true g l).k-J (site false g i).k| ≤ 2850 := by
    apply abs_le.mpr
    obtain ⟨x,y⟩ := triangle false g i
    obtain ⟨r,t⟩ := triangle true g l
    constructor <;> linarith only [x,y,r,t]
  have c : |(site true g l).k-(site false g i).k| ≤ 75 := by
    simp only [site]
    exact_mod_cast (distinct g i l).2
  have d := difference false g i true l
  have e : (site true g l).s-(site false g i).s=(l:ℝ)-i := by simp only [site]; ring
  rw [e] at d
  refine distance_aux (h.box u.inside true).room.1 (h.small_q p.inside u.inside false true) a b c d ?_
  have recover (r : Bool) (n : ℤ) (w : g.InRange .large n) :
      q r g n*(site r g n).ell=g.A+J (site r g n).k :=
    div_mul_cancel₀ _ (h.box w r).pos.ne'
  rw [← e,score,score]
  linarith only [recover true l u.inside,recover false i p.inside]

theorem Range.separate (h : Range g) (p : Hit false g i) (u : Hit true g l) (y : Data) :
    (orders false g y i).b + 1 < (orders true g y l).b ∨
      (orders true g y l).b + 1 < (orders false g y i).b := by
  have k : |l-i| < 3 := by exact_mod_cast h.distance p u
  rw [abs_lt] at k
  have e := (distinct g i l).1
  have a := integer false g y i
  have b := integer true g y l
  obtain ⟨n,r⟩ := even true g y l
  obtain ⟨m,d⟩ := even false g y i
  by_contra! q
  have x : n = m := by
    rcases lt_trichotomy n m with t|t|t <;> omega
  subst n
  omega
end

end
end EPI.Mixed.Effective.Twin
