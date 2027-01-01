import EPIPaperICommonAbsoluteSpeed

/-! Signed representatives, isolated omissions and uniform bounds on the offset -/

namespace EPI.Mixed.Effective
noncomputable section
set_option autoImplicit false
open EPI.Tail
open Finset
universe u


section
/-! Signed residue lifts preserve parity and leave at most a single omitted point -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

def index (a : Zone) (i : ℤ) := a.bottom+(13*i-a.bottom)%38

def keep (a : Zone) (i : ℤ) := index a i ≤ a.top

theorem bounds (a : Zone) (i : ℤ) : a.bottom ≤ index a i ∧ index a i < a.bottom+38 := by
  unfold index
  omega

theorem consecutive (a : Zone) (i : ℤ) :
    index a i = index a (i-1)+13 ∨ index a i = index a (i-1)-25 := by
  unfold index
  omega

theorem omitted (h : ¬keep a (i-1)) :
    a = .right ∧ keep a i ∧ keep a (i-2) ∧ index a i = index a (i-2)-12 := by
  have c := bounds a (i-1)
  have b : a=.right := by
    cases a <;> simp only [keep,Zone.top,Zone.bottom] at h c ⊢ <;> omega
  subst a
  have x := consecutive .right i
  have y := consecutive .right (i-1)
  rw [show i-1-1 = i-2 by omega] at y
  have p := bounds .right i
  have q := bounds .right (i-2)
  simp only [keep,Zone.top,Zone.bottom] at h c p q ⊢
  exact ⟨True.intro,by omega,by omega,by omega⟩

def powers (a : Zone) (y : Data) (i : ℤ) : Powers :=
  let A := 2*((i-3*index a i)/38)
  ⟨A,y.k-11*A-index a i⟩

theorem integer (a : Zone) (y : Data) (i : ℤ) :
    2 ∣ (powers a y i).a ∧ (powers a y i).a*19+3*index a i = i ∧
      11*(powers a y i).a+(powers a y i).b+index a i = y.k := by
  refine ⟨dvd_mul_right _ _,?_,?_⟩ <;> simp only [powers,index] <;> omega

end Absolute
end

section
/-! Absolute lattice, exact powers and both ends of the normalized level -/
namespace Absolute
variable {g : Strip} {x : Site} {d M t χ f : ℝ} {i l : ℤ} {z : ℚ} {y : Data} {P : Powers}
variable {a : Zone}

def site (a : Zone) (g : Strip) (i : ℤ) : Site := ⟨g.M,g.d,g.t,g.start+i,index a i⟩

def atSite (a : Zone) (g : Strip) (i : ℤ) :=
  keep a i ∧ -32 ≤ g.start+i ∧ g.start+i ≤ 9

theorem rect (h : Base a g) (v : atSite a g i) : Rect a (site a g i) :=
  ⟨h.scale,h.degree,h.mark,v.2,by
    change (a.bottom:ℝ) ≤ index a i ∧ (index a i:ℝ) ≤ a.top
    exact_mod_cast (show a.bottom ≤ index a i ∧ index a i ≤ a.top from ⟨(bounds _ _).1,v.1⟩)⟩

def offset (a : Zone) (g : Strip) (i : ℤ) :=
  (g.A+J (site a g i).k)/(site a g i).ell

def score (a : Zone) (g : Strip) (i : ℤ) :=
  (site a g i).s-offset a g i

theorem offset_eq (h : Base a g) (v : atSite a g i) :
    offset a g i*(site a g i).ell = g.A+J (site a g i).k :=
  div_mul_cancel₀ _ (by linarith only [(rect h v).room.1] : (site a g i).ell ≠ 0)

theorem triangular (h : Base a g) (v : atSite a g i) :
    0 ≤ J (site a g i).k ∧ J (site a g i).k ≤ 1540 := by
  have k := (rect h v).index_bounds
  have l : (site a g i).k ≤ -1 ∨ 0 ≤ (site a g i).k := by
    change (index a i:ℝ) ≤ -1 ∨ 0 ≤ (index a i:ℝ)
    exact_mod_cast (show index a i ≤ -1 ∨ 0 ≤ index a i by omega)
  unfold J
  constructor
  · rcases l with t|t
    · exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith only [t])
        (by linarith only [t])) (by norm_num)
    exact div_nonneg (mul_nonneg t (by linarith only [t])) (by norm_num)
  have r := mul_nonneg (sub_nonneg.mpr k.1) (sub_nonneg.mpr k.2)
  linarith only [k.2,r]

theorem offset_bounds (h : Base a g) (v : atSite a g i) :
    -35 < offset a g i ∧ offset a g i < 1.31 := by
  have k := (rect h v).room.1
  have p : 0 < (site a g i).ell := by linarith only [k]
  have l : 0.0087*g.M < (site a g i).ell := (rect h v).width.ell.1
  obtain ⟨t,u⟩ := triangular h v
  rw [offset,lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith only [l,h.bounds.1,h.bounds.2,h.scale,k,t,u]

end Absolute
end

end
end EPI.Mixed.Effective
