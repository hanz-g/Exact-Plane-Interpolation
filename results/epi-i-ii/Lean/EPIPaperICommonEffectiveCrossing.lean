import EPIPaperICommonEffectiveSplit

/-! The first excess, the isolated deletions, and the integral powers at a single speed -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! Index the shifted lattice by all integers, retaining the Euler correction exactly -/
/-- The three physical coordinates needed before choosing the integer powers. -/
structure Strip where
  M : ℝ
  d : ℝ
  t : ℝ

def J (k : ℝ) := k*(k+1)/2

def rep (i : ℤ) : ℤ := (13*i)%38

theorem rep_bounds (i : ℤ) : 0 ≤ rep i ∧ rep i ≤ 37 := by
  unfold rep; omega

theorem rep_unit (i : ℤ) : rep (i+1) = rep i+13 ∨ rep (i+1) = rep i-25 := by
  unfold rep; omega

namespace Strip

variable (g : Strip)

def A := (g.d^2-10*g.M^2+3*g.d-10*g.M-(10/9)*g.t^2)/2
def start := 14*g.d-45*g.M-5*g.t/3
def site (i : ℤ) : Site := ⟨g.M,g.d,g.t,g.start+i,rep i⟩

def powers (y : Data) (i : ℤ) : Powers :=
  let a := 2*((i-3*rep i)/38)
  ⟨a,y.k-11*a-rep i⟩

theorem even (y : Data) (i : ℤ) : 2 ∣ (powers y i).a := by
  exact dvd_mul_right _ _

theorem integer (y : Data) (i : ℤ) :
    (powers y i).a*19 + 3*rep i = i ∧ 11*(powers y i).a+(powers y i).b+rep i=y.k := by
  simp only [powers,rep]
  omega

def q (i : ℤ) := (g.A + J (g.site i).k) / (g.site i).ell
def f (i : ℤ) := (g.site i).s - g.q i

theorem linear (i : ℤ) : (g.site i).s = g.start+i := rfl
theorem modulus (i : ℤ) : (g.site i).k = rep i := rfl

theorem recover (i : ℤ) (p : 0 < (g.site i).ell) :
    g.f i*(g.site i).ell = (g.site i).ell*(g.site i).s-g.A-J (g.site i).k := by
  rw [f,q,sub_mul,div_mul_cancel₀ _ p.ne']
  ring

end Strip

structure Band (j : Row) (g : Strip) : Prop where
  scale : j.mean ≤ g.M
  degree : 3.16227766016*g.M ≤ g.d ∧
    g.d ≤ 3.16227766017*g.M+0.163+j.v*g.M/(2*3.16227766016)
  mark : -j.α*g.M ≤ g.t ∧ g.t ≤ j.β*g.M
  euler : -0.258*g.M ≤ g.A ∧ g.A ≤ 0.258*g.M + j.v*g.M^2/2
end

section
/-! Control the linear and triangular parts uniformly over the shifted rectangle -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

def InRange (g : Strip) (j : Row) (i : ℤ) :=
  -28 ≤ (g.site i).s ∧ (g.site i).s ≤ 37+j.B*g.M

theorem bounds (h : Band j g) (w : g.InRange j i) : Box j (g.site i) := by
  refine ⟨h.scale,h.degree,h.mark,w,?_⟩
  rw [modulus]
  exact_mod_cast rep_bounds i

theorem Mpos (h : Band j g) : 0 < g.M := by
  have t := h.scale
  cases j <;> simp only [Row.mean] at t <;> linarith only [t]

theorem Bpos (h : Band j g) : 0 < j.B*g.M := by
  exact mul_pos (by cases j <;> norm_num [Row.B]) (Mpos h)

theorem triangle {k : ℝ} (a : 0 ≤ k) (b : k ≤ 37) : 0 ≤ J k ∧ J k ≤ 703 := by
  unfold J
  exact ⟨by positivity,by nlinarith only [a,b]⟩

theorem q_bound (h : Band j g) (w : g.InRange j i) :
    -29 < g.q i ∧ g.q i < 30+j.B*g.M := by
  have a := bounds h w
  have g0 := Mpos h
  have p : 0.0089*g.M < (g.site i).ell := a.size.ell.1
  have b := a.large.2.1
  have v : 0 < (g.site i).ell := by linarith only [b]
  have t := triangle a.residue.1 a.residue.2
  have y : j.v < 2*0.0089*j.B := by cases j <;> norm_num [Row.v,Row.B]
  have c : j.v*g.M^2/2 < j.B*g.M*(g.site i).ell := by
    linarith only [mul_lt_mul_of_pos_right y (sq_pos_of_pos g0),mul_lt_mul_of_pos_left p (Bpos h)]
  rw [q,lt_div_iff₀ v,div_lt_iff₀ v]
  constructor <;> linarith only [h.euler.1,h.euler.2,p,t.1,t.2,b,c,g0]

theorem cap_bound (j : Row) (s k : ℝ) : 5.56 ≤ j.cap s k ∧ j.cap s k ≤ 5.70 := by
  unfold Row.cap
  split_ifs <;> norm_num

end Strip
end

section
/-! Take the least retained level exceeding its own ceiling, without continuity or monotonicity -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

def Retained (g : Strip) (j : Row) (i : ℤ) := j.keep (g.site i).s (g.site i).k

def Excess (g : Strip) (j : Row) (i : ℤ) :=
  g.InRange j i ∧ g.Retained j i ∧ j.cap (g.site i).s (g.site i).k < g.f i

theorem last_excess (h : Band j g) : ∃ i, g.Excess j i := by
  let i := ⌊37+j.B*g.M-g.start⌋
  have p : (i:ℝ) ≤ 37+j.B*g.M-g.start := Int.floor_le _
  have a : 37+j.B*g.M-g.start < (i:ℝ)+1 := Int.lt_floor_add_one _
  have l : 36+j.B*g.M < (g.site i).s := by rw [linear]; linarith only [a]
  have q : 0 < (g.site i).s := by linarith only [l,Bpos h]
  have w : g.InRange j i := ⟨by linarith only [q],by rw [linear]; linarith only [p]⟩
  refine ⟨i,w,Or.inr (Or.inr q.le),?_⟩
  unfold f
  linarith only [l,(q_bound h w).2,(cap_bound j (g.site i).s (g.site i).k).2]

theorem first_excess (h : Band j g) : ∃ i, g.Excess j i ∧ ∀ l, g.Excess j l → i ≤ l := by
  apply Int.exists_least_of_bdd _ (last_excess h)
  refine ⟨⌈-28-g.start⌉,fun l v => Int.ceil_le.mpr ?_⟩
  have a := v.1.1
  rw [linear] at a
  linarith only [a]

theorem before (h : Band j g) (v : g.Excess j i) :
    g.InRange j (i-1) ∧ g.InRange j (i-2) := by
  have b := v.2.2
  unfold f at b
  have a : -26 < (g.site i).s := by
    linarith only [(cap_bound j (g.site i).s (g.site i).k).1,(q_bound h v.1).1,b]
  have u := v.1.2
  unfold InRange
  simp only [linear,Int.cast_sub,Int.cast_one,Int.cast_ofNat] at a u ⊢
  exact ⟨⟨by linarith only [a],by linarith only [u]⟩,
    ⟨by linarith only [a],by linarith only [u]⟩⟩

end Strip
end

section
/-! All possible moves between consecutive retained points, including an isolated deletion -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

def Step (g : Strip) (j : Row) (l i : ℤ) :=
  ((g.site i).s=(g.site l).s+1 ∧
    ((g.site i).k=(g.site l).k+13 ∨ (g.site i).k=(g.site l).k-25)) ∨
  (j=.all ∧ (g.site l).s<0 ∧ (g.site i).s=(g.site l).s+2 ∧
    (g.site i).k=(g.site l).k-12 ∧ (g.site l).k ≤ 24)

theorem skip (w : ¬g.Retained j (i-1)) :
    g.Retained j (i-2) ∧ g.Step j (i-2) i := by
  unfold Retained Row.keep at w
  push Not at w
  have a : j=.all := by cases j <;> simp_all
  have k := w.2.1
  rw [modulus] at k
  have r : 29 < rep (i-1) := by exact_mod_cast k
  have p := rep_unit (i-2)
  have q := rep_unit (i-1)
  rw [show i-2+1=i-1 by omega] at p
  rw [sub_add_cancel] at q
  have := rep_bounds (i-1)
  have := rep_bounds (i-2)
  have := rep_bounds i
  have h : (g.site (i-2)).k ≤ 24 := by rw [modulus]; exact_mod_cast (show rep (i-2) ≤ 24 by omega)
  refine ⟨Or.inr (Or.inl (by linarith only [h])),Or.inr ⟨a,?_,?_,?_,h⟩⟩
  · have v := w.2.2
    simp only [linear,Int.cast_sub,Int.cast_one,Int.cast_ofNat] at v ⊢
    linarith only [v]
  · simp only [linear,Int.cast_sub,Int.cast_ofNat]; ring
  rw [modulus,modulus]
  exact_mod_cast (show rep i=rep (i-2)-12 by omega)

theorem consecutive (g : Strip) (j : Row) (i : ℤ) : g.Step j (i-1) i := by
  left
  constructor
  · simp only [linear,Int.cast_sub,Int.cast_one]; ring
  have h := rep_unit (i-1)
  rw [sub_add_cancel] at h
  rw [modulus,modulus]
  exact_mod_cast h

theorem predecessor (h : Band j g) :
    ∃ l i : ℤ, g.InRange j l ∧ g.Retained j l ∧ g.Step j l i ∧ g.Excess j i ∧
      g.f l ≤ j.cap (g.site l).s (g.site l).k := by
  obtain ⟨i,v,w⟩ := first_excess h
  obtain ⟨a,b⟩ := before h v
  have c (l : ℤ) (p : g.InRange j l) (q : g.Retained j l) (u : l < i) :
      g.f l ≤ j.cap (g.site l).s (g.site l).k :=
    le_of_not_gt fun k => u.not_ge (w l ⟨p,q,k⟩)
  by_cases z : g.Retained j (i-1)
  · exact ⟨i-1,i,a,z,g.consecutive j i,v,c _ a z (by omega)⟩
  obtain ⟨m,n⟩ := skip z
  exact ⟨i-2,i,b,m,n,v,c _ b m (by omega)⟩

end Strip
end

section
/-! Clear one positive denominator to bound a jump across the shifted lattice -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

theorem delta (g : Strip) (l i : ℤ) :
    19*((g.site i).ell-(g.site l).ell) =
      -4*((g.site i).s-(g.site l).s)+12*((g.site i).k-(g.site l).k) := by
  simp only [Site.ell,site]
  ring

theorem jump (h : Band j g) (v : g.InRange j l) (w : g.InRange j i) :
    (g.f i-g.f l-((g.site i).s-(g.site l).s))*(g.site i).ell =
      g.q l*((g.site i).ell-(g.site l).ell)+J (g.site l).k-J (g.site i).k := by
  have p (r : ℤ) (b : g.InRange j r) : g.q r*(g.site r).ell = g.A+J (g.site r).k := by
    exact div_mul_cancel₀ _ (by linarith only [(bounds h b).large.2.1] :
      (g.site r).ell ≠ 0)
  unfold f
  linarith only [p l v,p i w]

theorem jump_lt (h : Band j g) (v : g.InRange j l) (w : g.InRange j i) {b c u : ℝ}
    (s : (g.site i).s=(g.site l).s+b)
    (t : (g.site i).ell-(g.site l).ell=c)
    (d : g.q l*c+J (g.site l).k-J (g.site i).k < (u-b)*(g.site i).ell) :
    g.f i-g.f l < u := by
  have r := jump h v w
  rw [s,add_sub_cancel_left,t] at r
  rw [← r] at d
  have p : 0 < (g.site i).ell := by linarith only [(bounds h w).large.2.1]
  exact (sub_lt_sub_iff_right b).mp ((mul_lt_mul_iff_left₀ p).mp d)

theorem plus_bound (h : Band j g) (v : g.InRange j l) (w : g.InRange j i) :
    8*g.q l < (if j=.all then 0.30 else 0.16)*(g.site i).ell := by
  have p := (q_bound h v).2
  have a : 0.0089*g.M < (g.site i).ell := (bounds h w).size.ell.1
  have m := h.scale
  cases j <;> norm_num [Row.mean,Row.B] at p m ⊢ <;> linarith only [m,p,a]

end Strip
end

section
/-! The positive residue step and the double step use different next ceilings -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

theorem up (h : Band j g) (v : g.InRange j l) (w : g.Excess j i)
    (s : (g.site i).s=(g.site l).s+1) (t : (g.site i).k=(g.site l).k+13) :
    j.floor0 < g.f l ∧ (3 ≤ (g.site l).s → j.floor1 < g.f l) := by
  have d : (g.site i).ell-(g.site l).ell=8 := by linarith only [g.delta l i,s,t]
  have r := jump_lt h v w.1 (u:=1+(if j=.all then 0.30 else 0.16)) s d (by
    rw [t]
    unfold J
    linarith only [plus_bound h v w.1,(bounds h v).residue.1])
  have y := w.2.2
  cases j with
  | all =>
    have c := (cap_bound .all (g.site i).s (g.site i).k).1
    norm_num at r
    exact ⟨by unfold Row.floor0; linarith only [c,y,r],
      fun _ => by unfold Row.floor1; linarith only [c,y,r]⟩
  | large =>
    norm_num [Row.cap] at r y
    exact ⟨by unfold Row.floor0; linarith only [y,r],
      fun _ => by unfold Row.floor1; linarith only [y,r]⟩

theorem across_skip (h : Band .all g) (v : g.InRange .all l) (w : g.Excess .all i)
    (s : (g.site i).s=(g.site l).s+2) (t : (g.site i).k=(g.site l).k-12)
    (k : (g.site l).k ≤ 24) : 3.13 < g.f l := by
  have d : (g.site i).ell-(g.site l).ell= -8 := by linarith only [g.delta l i,s,t]
  have r := jump_lt h v w.1 (u:=2.52) s d (by
    rw [t]
    unfold J
    linarith only [(q_bound h v).1,k,(bounds h w.1).large.2.1])
  have c : 5.65 ≤ Row.all.cap (g.site i).s (g.site i).k := by
    have b : ¬ 12 < (g.site i).k := by linarith only [t,k]
    simp only [Row.cap,b,ite_false,reduceCtorEq]
    split <;> norm_num
  linarith only [r,c,w.2.2]

end Strip
end

section
/-! The negative residue step sharpens only in the nonempty slow range -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

theorem down (h : Band j g) (v : g.InRange j l) (w : g.Excess j i)
    (s : (g.site i).s=(g.site l).s+1) (t : (g.site i).k=(g.site l).k-25)
    (b : g.f l ≤ j.cap (g.site l).s (g.site l).k) :
    j.floor0 < g.f l ∧ (3 ≤ (g.site l).s → j.floor1 < g.f l) := by
  have d : (g.site i).ell-(g.site l).ell= -16 := by linarith only [g.delta l i,s,t]
  have r : J (g.site l).k-J (g.site i).k ≤ 625 := by
    rw [t]
    unfold J
    linarith only [(bounds h v).residue.2]
  have y := w.2.2
  have p := (q_bound h v).1
  have e := (bounds h w.1).large.1
  have x := (cap_bound j (g.site l).s (g.site l).k).2
  cases j with
  | all =>
    have a := (cap_bound .all (g.site i).s (g.site i).k).1
    norm_num [Row.L] at e
    constructor
    · have u := jump_lt h v w.1 (u:=2.23) s d (by linarith only [p,r,e])
      unfold Row.floor0
      linarith only [u,a,y]
    intro k
    have m : -2.70 ≤ g.q l := by unfold f at b; linarith only [x,b,k]
    have u := jump_lt h v w.1 (u:=1.77) s d (by linarith only [m,r,e])
    have c : ¬ 12 < (g.site i).k := by linarith only [t,(bounds h v).residue.2]
    have q : ¬(g.site i).s < 0 := by linarith only [s,k]
    simp [Row.cap,c,q] at y
    unfold Row.floor1
    linarith only [u,y]
  | large =>
    norm_num [Row.L,Row.cap] at e b y
    constructor
    · have u := jump_lt h v w.1 (u:=1.31) s d (by linarith only [p,r,e])
      unfold Row.floor0
      linarith only [u,y]
    intro k
    have m : -2.63 ≤ g.q l := by unfold f at b; linarith only [b,k]
    have u := jump_lt h v w.1 (u:=1.16) s d (by linarith only [m,r,e])
    unfold Row.floor1
    linarith only [u,y]

end Strip
end

section
/-! A retained lattice point with the two scale-dependent margins -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

theorem crossing (h : Band j g) :
    ∃ i : ℤ, Box j (g.site i) ∧ g.Retained j i ∧ Crossed j (g.site i) (g.f i) := by
  obtain ⟨l,i,v,c,a,r,b⟩ := predecessor h
  refine ⟨l,bounds h v,c,?_⟩
  suffices u : j.floor0 < g.f l ∧ (3 ≤ (g.site l).s → j.floor1 < g.f l) from
    ⟨u.1,u.2,b⟩
  rcases a with ⟨s,t|t⟩|⟨rfl,y,s,t,k⟩
  · exact up h v r s t
  · exact down h v r s t b
  exact ⟨across_skip h v r s t k,fun z => (y.not_ge (le_trans (by norm_num) z)).elim⟩

end Strip
end

section
/-! Identify the shifted lattice with the two actual integer powers and their Euler cost -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

structure Represents (g : Strip) (y : Data) : Prop where
  kd : 10*g.M-3*g.d = y.k
  marked : 67*g.d-212*g.M-2*g.t = y.e
  rest : 19*g.M-6*g.d-g.t = y.x

variable {y : Data}

theorem Represents.exact (h : g.Represents y) (i : ℤ) :
    Exact (g.site i) y (powers y i) := by
  have r := congrArg (fun a : ℤ => (a:ℝ)) (integer y i).1
  have u := congrArg (fun a : ℤ => (a:ℝ)) (integer y i).2
  push_cast at r u
  have a : (g.site i).a=(powers y i).a := by
    simp only [Site.a,site,start]
    linarith only [r]
  have e : (g.site i).N=y.k := h.kd
  refine ⟨a,?_,e,h.marked,h.rest⟩
  linarith only [a,e,(g.site i).identities.1,u,g.modulus i]

theorem Represents.euler (h : g.Represents y) (i : ℤ) :
    y.deficit (powers y i) = (g.site i).ell*(g.site i).s-g.A-J (g.site i).k := by
  have a := h.exact i
  rw [Data.deficit,Data.change,← a.fast,← a.slow,← a.marked,← a.rest]
  simp only [J,A,Site.a,Site.b,Site.e,Site.old,Site.ell,site]
  ring

theorem Represents.deficit (h : g.Represents y) (v : Box j (g.site i)) :
    y.deficit (powers y i) = g.f i*(g.site i).ell :=
  (h.euler i).trans (g.recover i (by linarith only [v.large.2.1])).symm

end Strip
end

section
/-! Full arithmetic choice before any geometric specialization -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

structure Selected (j : Row) (g : Strip) (y : Data) (i : ℤ) (z : ℚ) : Prop where
  even : 2 ∣ (powers y i).a
  contact : Contact (powers y i) z
  exact : Exact (g.site i) y (powers y i)
  value : y.deficit (powers y i) = g.f i*(g.site i).ell
  numeric : Numeric j (g.site i) (g.f i) z
  crossed : Crossed j (g.site i) (g.f i)
  shares : 0 < y.ef (powers y i) z ∧ y.ef (powers y i) z < (powers y i).a ∧
    0 < y.es (powers y i) z ∧ (y.es (powers y i) z:ℝ) < (g.site i).ts

/-- The lattice site is chosen independently of the denominator request. -/
theorem select {y : Data} (h : Band j g) (r : g.Represents y) :
    ∃ i : ℤ, ∀ N : ℕ, ∃ z : ℚ, N < z.den ∧ Selected j g y i z := by
  obtain ⟨i,b,w,m⟩ := crossing h
  refine ⟨i,fun N => ?_⟩
  have a := r.exact i
  have d := r.deficit b
  obtain ⟨z,u,n⟩ := a.choose b w (g.f i) (max N (powers y i).b.toNat)
  have e := max_lt_iff.mp u
  exact ⟨z,e.1,even y i,a.contact n e.2,a,d,n,m,a.split n m d⟩

end Strip
end

end
end EPI.Mixed.Effective
