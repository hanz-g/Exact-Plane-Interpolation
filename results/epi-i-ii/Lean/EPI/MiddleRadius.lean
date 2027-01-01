import EPI.MiddleUnified

/-! A uniform interval in which both slopes remain interior. The endpoint has an explicit rational displacement. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

variable {r : Row} {ε : ℝ} {i : ℕ}

def radius (r : Row) := 1/(2*(r.a:ℝ)*r.den)

def Values (r : Row) (l s : ℝ) : Prop :=
  0 < l ∧ l < 1 ∧ 0 < s ∧ s < 1 ∧ ∀ i, i < r.a →
    Strict (1/4+l*r.j i/2) (poles r 0 i) ∧
    Strict (-1/4+l*r.j i/2) (poles r 1 i) ∧
    Strict ((9-(liftAt r.m:ℝ))*r.n/2+(1-s)*r.j i/2) (poles r 2 i) ∧
    Strict ((liftAt r.m:ℝ)*r.n/2-s*r.j i/2) (right r i)

theorem Ready.pos (u : Ready r) : (0:ℝ) < r.den := by exact_mod_cast u.den

theorem Ready.radius_pos (u : Ready r) : 0 < radius r := by
  have := u.size
  have := u.pos
  unfold radius
  positivity

theorem Ready.bound (u : Ready r) (p : 0 < ε) (q : ε ≤ radius r) :
    2*(r.den:ℝ)*ε*r.a ≤ 1 ∧ 2*(r.den:ℝ)*ε < 1 := by
  have := u.size
  have := u.pos
  have b := (le_div_iff₀ (show (0:ℝ)<2*r.a*r.den by positivity)).mp q
  have a : 1 < (r.a:ℝ) := by
    have := u.even
    exact_mod_cast (show 1 < r.a by omega)
  constructor
  · linarith only [b]
  have e := mul_lt_mul_of_pos_left a (show (0:ℝ)<2*r.den*ε by positivity)
  linarith only [e,b]

theorem Ready.interior (u : Ready r) (p : 0 < ε) (q : ε ≤ radius r) :
    0 < r.slope+ε ∧ r.slope+ε < 1 ∧ 0 < r.shortSlope+ε ∧ r.shortSlope+ε < 1 := by
  have := u.pos
  obtain ⟨s,b,l,h⟩ := u.slopes
  have f := (u.bound p q).2
  have i : (r.lam:ℝ)+1 ≤ 2*r.den := by exact_mod_cast (show r.lam+1 ≤ 2*r.den by omega)
  have k : (r.sig:ℝ)+1 ≤ r.den := by exact_mod_cast (show r.sig+1 ≤ r.den by omega)
  unfold Row.slope Row.shortSlope
  refine ⟨by positivity,?_,by positivity,?_⟩
  · rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
    linarith only [i,f]
  · rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
    linarith only [k,f]

theorem Ready.small_step (u : Ready r) (p : 0 < ε) (q : ε ≤ radius r) (w : i < r.a) :
    |(2*(r.den:ℝ)*ε)*r.j i| < 1 := by
  have := u.pos
  have v : 0 < 2*(r.den:ℝ)*ε := by positivity
  rw [abs_mul,abs_of_pos v]
  have z : |(r.j i:ℝ)| < r.a := by exact_mod_cast (Row.odd u.even i w).2
  exact (mul_lt_mul_of_pos_left z v).trans_le (u.bound p q).1

end One

end
end EPI.Tail.Middle
