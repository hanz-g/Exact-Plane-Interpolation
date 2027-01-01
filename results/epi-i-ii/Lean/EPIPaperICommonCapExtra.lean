import EPIPaperICommonEffectiveMoving

/-! Preserve the large residue gain through the first crossing -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! At large residues retain the full gain in the total slow allowance -/
def Row.steep : Row → ℝ
  | .all => 1.70
  | .large => 1.63

def Extra (j : Row) (x : Site) (f : ℝ) :=
  3 ≤ x.s → 25 ≤ x.k →
    j.steep*x.ell+16*(x.s-3)-616 < f*x.ell-x.ts

namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

theorem down_extra (h : Band j g) (v : g.InRange j l) (w : g.Excess j i)
    (s : (g.site i).s=(g.site l).s+1) (t : (g.site i).k=(g.site l).k-25) :
    Extra j (g.site l) (g.f l) := by
  intro k _
  have q := (bounds h v).residue.2
  have l0 : 0 < (g.site l).ell := by linarith only [(bounds h v).large.2.1]
  have i0 : 0 < (g.site i).ell := by linarith only [(bounds h w.1).large.2.1]
  have d : (g.site i).ell=(g.site l).ell-16 := by linarith only [g.delta l i,s,t]
  have y := w.2.2
  have c : ¬12 < (g.site i).k := by linarith only [t,q]
  have a : ¬(g.site i).s < 0 := by linarith only [s,k]
  have z := mul_lt_mul_of_pos_right y i0
  rw [g.recover i i0] at z
  rw [g.recover l l0,Site.ts]
  cases j <;> simp only [Row.steep,Row.cap,c,a,ite_true,ite_false,reduceCtorEq] at z ⊢
  all_goals
    rw [s,t,d] at z
    unfold J at z ⊢
    linarith only [z,q]

theorem extra (h : Band j g) (v : g.InRange j l) (w : g.Excess j i)
    (a : g.Step j l i) : Extra j (g.site l) (g.f l) := by
  rcases a with ⟨s,t|t⟩|⟨_,y,_⟩
  · intro _ k
    exfalso
    linarith only [t,k,(bounds h w.1).residue.2]
  · exact down_extra h v w s t
  intro x _
  exfalso
  linarith only [x,y]

end Strip
end

section
/-! Keep the extra margin when choosing integral powers before the speed -/
namespace Strip
variable {g : Strip} {j : Row} {i l : ℤ}

theorem protect {y : Data} (h : Band j g) (e : g.Represents y) :
    ∃ l : ℤ, Extra j (g.site l) (g.f l) ∧
      ∀ N : ℕ, ∃ z : ℚ, N < z.den ∧ Selected j g y l z := by
  obtain ⟨l,i,v,c,a,r,b⟩ := predecessor h
  refine ⟨l,extra h v r a,fun N => ?_⟩
  have u : j.floor0 < g.f l ∧ (3 ≤ (g.site l).s → j.floor1 < g.f l) := by
    rcases a with ⟨s,t|t⟩|⟨rfl,y,s,t,k⟩
    · exact up h v r s t
    · exact down h v r s t b
    exact ⟨across_skip h v r s t k,fun z => (y.not_ge (le_trans (by norm_num) z)).elim⟩
  have w : Crossed j (g.site l) (g.f l) := ⟨u.1,u.2,b⟩
  have d := e.deficit (bounds h v)
  have p := e.exact l
  obtain ⟨z,k,m⟩ := p.choose (bounds h v) c (g.f l) (max N (powers y l).b.toNat)
  obtain ⟨b₀,b₁⟩ := max_lt_iff.mp k
  exact ⟨z,b₀,even y l,p.contact m b₁,p,d,m,w,p.split m w d⟩

end Strip
end

end
end EPI.Mixed.Effective
