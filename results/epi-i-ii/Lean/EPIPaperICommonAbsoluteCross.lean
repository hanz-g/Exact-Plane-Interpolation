import EPIPaperICommonAbsoluteLattice
import EPIPaperICommonAbsoluteSplit

/-! First crossing on a retained site and integer powers before selecting the speed -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! Least retained excess in the absolute strip -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

def Excess (a : Zone) (g : Strip) (i : ℤ) :=
  atSite a g i ∧ 5.53 < score a g i

theorem last_excess (h : Base a g) : ∃ i, Excess a g i := by
  let i := ⌊9-g.start⌋
  have p : (i:ℝ) ≤ 9-g.start := Int.floor_le _
  have q : 9-g.start < (i:ℝ)+1 := Int.lt_floor_add_one _
  have aux (l : ℤ) (v : keep a l) (s : 7 < g.start+l) (u : g.start+l ≤ 9) :
      ∃ j, Excess a g j := by
    have w : atSite a g l := ⟨v,by linarith only [s],u⟩
    refine ⟨l,w,?_⟩
    change 5.53 < g.start+l-offset a g l
    linarith only [s,(offset_bounds h w).2]
  by_cases v : keep a i
  · exact aux i v (by linarith only [q]) (by linarith only [p])
  have t := (omitted (a:=a) (i:=i+1) (by simpa using v)).2.2.1
  rw [show i+1-2=i-1 by omega] at t
  apply aux (i-1) t <;> push_cast <;> linarith only [p,q]

theorem first_excess (h : Base a g) : ∃ i, Excess a g i ∧ ∀ l, Excess a g l → i ≤ l := by
  apply Int.exists_least_of_bdd _ (last_excess h)
  refine ⟨⌈-32-g.start⌉,fun l v => Int.ceil_le.mpr ?_⟩
  linarith only [v.1.2.1]

def Step (a : Zone) (g : Strip) (l i : ℤ) : Prop :=
  ((site a g i).s=(site a g l).s+1 ∧
    ((site a g i).k=(site a g l).k+13 ∨ (site a g i).k=(site a g l).k-25)) ∨
  (a=.right ∧ (site a g i).s=(site a g l).s+2 ∧ (site a g i).k=(site a g l).k-12)

theorem predecessor (h : Base a g) :
    ∃ l i : ℤ, atSite a g l ∧ score a g l ≤ 5.53 ∧ Excess a g i ∧ Step a g l i := by
  obtain ⟨i,v,w⟩ := first_excess h
  have u : 5.53 < g.start+i-offset a g i := v.2
  have b : -30 < g.start+i := by linarith only [u,(offset_bounds h v.1).1]
  have p (l : ℤ) (s : keep a l) (k : i-2 ≤ l) (t : l < i) :
      atSite a g l ∧ score a g l ≤ 5.53 := by
    have r : (i:ℝ)-2 ≤ l := by exact_mod_cast k
    have q : (l:ℝ) < i := by exact_mod_cast t
    have m : atSite a g l := ⟨s,by linarith only [b,r],by linarith only [v.1.2.2,q]⟩
    exact ⟨m,le_of_not_gt fun z => t.not_ge (w l ⟨m,z⟩)⟩
  by_cases y : keep a (i-1)
  · obtain ⟨j,k⟩ := p _ y (by omega) (by omega)
    refine ⟨_,_,j,k,v,Or.inl ⟨?_,?_⟩⟩
    · simp only [site,Int.cast_sub,Int.cast_one];ring
    simp only [site]
    exact_mod_cast consecutive a i
  obtain ⟨c,_,e,r⟩ := omitted y
  obtain ⟨j,k⟩ := p _ e (by omega) (by omega)
  refine ⟨_,_,j,k,v,Or.inr ⟨c,?_,?_⟩⟩
  · simp only [site,Int.cast_sub,Int.cast_ofNat];ring
  simp only [site]
  exact_mod_cast r

end Absolute
end

section
/-! An exact jump identity independent of the three representative choices -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

theorem delta (a : Zone) (g : Strip) (l i : ℤ) :
    19*((site a g i).ell-(site a g l).ell) =
      -4*((site a g i).s-(site a g l).s)+12*((site a g i).k-(site a g l).k) := by
  simp only [Site.ell,site]
  ring

theorem jump (h : Base a g) (v : atSite a g l) (w : atSite a g i) :
    (score a g i-score a g l-((site a g i).s-(site a g l).s))*(site a g i).ell =
      offset a g l*((site a g i).ell-(site a g l).ell)+
        J (site a g l).k-J (site a g i).k := by
  unfold score
  linarith only [offset_eq h v,offset_eq h w]

theorem lower (h : Base a g) (v : atSite a g l) (w : Excess a g i) {b c u : ℝ}
    (s : (site a g i).s=(site a g l).s+b)
    (t : (site a g i).ell-(site a g l).ell=c)
    (d : offset a g l*c+J (site a g l).k-J (site a g i).k < (5.53-u-b)*(site a g i).ell) :
    u < score a g l := by
  have r := jump h v w.1
  rw [s,add_sub_cancel_left,t] at r
  rw [← r] at d
  have p : 0 < (site a g i).ell := by linarith only [(rect h w.1).room.1]
  linarith only [w.2,(mul_lt_mul_iff_left₀ p).mp d]

theorem up (h : Base a g) (v : atSite a g l) (w : Excess a g i)
    (s : (site a g i).s=(site a g l).s+1) (t : (site a g i).k=(site a g l).k+13) :
    4.04 < score a g l := by
  have d : (site a g i).ell-(site a g l).ell=8 := by linarith only [delta a g l i,s,t]
  apply lower h v w s d
  rw [t]
  unfold J
  linarith only [(offset_bounds h v).2,(rect h v).index_bounds.1,(rect h w.1).room.1]

theorem across (h : Base .right g) (v : atSite .right g l) (w : Excess .right g i)
    (s : (site .right g i).s=(site .right g l).s+2)
    (t : (site .right g i).k=(site .right g l).k-12) : 3.32 < score .right g l := by
  have d : (site .right g i).ell-(site .right g l).ell= -8 := by
    linarith only [delta .right g l i,s,t]
  have u := (rect h v).index.2
  norm_num [Zone.top] at u
  apply lower h v w s d
  rw [t]
  unfold J
  linarith only [(offset_bounds h v).1,u,(rect h w.1).room.1]

end Absolute
end

section
/-! Cross the ceiling at a retained lattice point, allowing a skip at the right -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

theorem down (h : Base a g) (v : atSite a g l) (w : Excess a g i)
    (s : (site a g i).s=(site a g l).s+1) (t : (site a g i).k=(site a g l).k-25)
    (b : score a g l ≤ 5.53) : Level a (site a g l) (score a g l) := by
  have d : (site a g i).ell-(site a g l).ell= -16 := by linarith only [delta a g l i,s,t]
  refine ⟨rect h v,lower h v w s d ?_,b,?_⟩
  · rw [t]
    unfold J
    linarith only [(offset_bounds h v).1,(rect h v).index_bounds.2,(rect h w.1).room.1]
  intro m u
  have q : -2.53 ≤ offset a g l := by unfold score at b;linarith only [b,u]
  have k := (rect h v).index.2
  subst a
  norm_num [Zone.top] at k
  apply lower h v w s d
  rw [t]
  unfold J
  linarith only [q,k,(rect h w.1).room.1]

theorem crossing (h : Base a g) : ∃ l, atSite a g l ∧ Level a (site a g l) (score a g l) := by
  obtain ⟨l,i,v,b,w,e⟩ := predecessor h
  refine ⟨l,v,?_⟩
  rcases e with ⟨s,t|t⟩|⟨rfl,s,t⟩
  · have u := up h v w s t
    exact ⟨rect h v,by linarith only [u],b,fun _ _ => u⟩
  · exact down h v w s t b
  exact ⟨rect h v,across h v w s t,b,by intro p;contradiction⟩

end Absolute
end

section
/-! Exact integer representatives and a fixed choice before taking large denominators -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

theorem realization (h : g.Represents y) (a : Zone) (i : ℤ) :
    Exact (site a g i) y (powers a y i) := by
  have r := congrArg (fun a : ℤ => (a:ℝ)) (integer a y i).2.1
  have u := congrArg (fun a : ℤ => (a:ℝ)) (integer a y i).2.2
  push_cast at r u
  have f : (site a g i).a=(powers a y i).a := by
    simp only [Site.a,site,Strip.start]
    linarith only [r]
  have e : (site a g i).N=y.k := h.kd
  have k : (site a g i).k = index a i := rfl
  refine ⟨f,?_,e,h.marked,h.rest⟩
  linarith only [f,e,(site a g i).identities.1,u,k]

theorem deficit (h : g.Represents y) (b : Base a g) (v : atSite a g i) :
    y.deficit (powers a y i) = score a g i*(site a g i).ell := by
  have t := realization h a i
  have e : y.deficit (powers a y i) =
      (site a g i).ell*(site a g i).s-g.A-J (site a g i).k := by
    rw [Data.deficit,Data.change,← t.fast,← t.slow,← t.marked,← t.rest]
    simp only [J,Strip.A,Site.a,Site.b,Site.e,Site.old,Site.ell,site]
    ring
  unfold score
  linarith only [e,offset_eq b v]

structure Selected (a : Zone) (g : Strip) (y : Data) (i : ℤ) (z : ℚ) : Prop where
  even : 2 ∣ (powers a y i).a
  contact : Contact (powers a y i) z
  exact : Exact (site a g i) y (powers a y i)
  value : y.deficit (powers a y i) = score a g i*(site a g i).ell
  numeric : Speed a (site a g i) (score a g i) z
  shares : 0 < y.ef (powers a y i) z ∧ y.ef (powers a y i) z < (powers a y i).a ∧
    0 < y.es (powers a y i) z ∧ (y.es (powers a y i) z:ℝ) < (site a g i).ts

theorem select (h : Base a g) (r : g.Represents y) :
    ∃ i : ℤ, ∀ N : ℕ, ∃ z : ℚ, N < z.den ∧ Selected a g y i z := by
  obtain ⟨i,v,w⟩ := crossing h
  have e := realization r a i
  have d := deficit r h v
  refine ⟨i,fun N => ?_⟩
  obtain ⟨z,u,n⟩ := w.choose (max N (powers a y i).b.toNat)
  have b := max_lt_iff.mp u
  exact ⟨z,b.1,(integer a y i).1,Speed.contact e n b.2,e,d,n,Speed.split e n d⟩

end Absolute
end

end
end EPI.Mixed.Effective
