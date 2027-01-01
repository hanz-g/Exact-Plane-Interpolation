import EPI.TailResidualFrame

/-! Numerical consequence of restriction to F. At degree zero we derive the bound for every two successive subtractions explicitly. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

open Class

structure Restrictions (h cost : Class → ℤ) : Prop where
  negative : ∀ D : Class, D.p < 0 ∨ D.q < 0 → h D ≤ 0
  sequence : ∀ D : Class, h D ≤ h (D.subtractF 1)+cost D
  positive : ∀ D : Class, 0 < D.p → cost D ≤ D.p
  zero : ∀ D : Class, D.p = 0 → cost D ≤ 1
  normal : ∀ D : Class, D.p = 0 → 0 < cost D → cost (D.subtractF 1) ≤ 0

variable {h cost : Class → ℤ} {D : Class} {l S k : ℤ}

theorem twice (D : Class) : (D.subtractF 1).subtractF 1 = D.subtractF 2 := by
  simp only [subtractF,Class.mk.injEq]
  exact ⟨by omega,by omega,funext fun _ => by omega⟩

theorem Restrictions.pair (t : Restrictions h cost) (g : D.Frame l 0 k) :
    h D ≤ h (D.subtractF 2)+1 := by
  have u := t.sequence D
  have i := t.sequence (D.subtractF 1)
  rw [twice] at i
  have y : D.p = 0 := by rw [g.coords.2.1,mul_zero]
  have z : (D.subtractF 1).p = 0 := by rw [(g.subtract 1).coords.2.1,mul_zero]
  rcases le_or_gt (cost D) 0 with p|p
  · have := t.zero _ z
    omega
  have := t.zero _ y
  have := t.normal _ y p
  omega

theorem Restrictions.positive_steps (t : Restrictions h cost) (g : D.Frame l S k)
    (i : 0 < S) (n : ℕ) (u : l < 3*(n:ℤ)) : h D ≤ 3*S*n := by
  induction n generalizing D l with
  | zero =>
    have f := g.coords.2.2
    have := t.negative D (Or.inr (by omega))
    simp only [Nat.cast_zero,mul_zero]
    assumption
  | succ n ih =>
    have e := ih (g.subtract 1) (by omega)
    have y := g.coords.2.1
    have := t.positive D (by omega)
    push_cast
    linarith only [t.sequence D,e,this,y]

theorem Restrictions.zero_steps (t : Restrictions h cost) (g : D.Frame l 0 k)
    (n : ℕ) (u : l < 6*(n:ℤ)) : h D ≤ n := by
  induction n generalizing D l with
  | zero =>
    have f := g.coords.2.2
    have := t.negative D (Or.inr (by omega))
    omega
  | succ n ih =>
    have e := ih (g.subtract 2) (by omega)
    have := t.pair g
    omega

theorem Restrictions.positive_bound (t : Restrictions h cost) (g : D.Frame l S k)
    (a : 0 ≤ l) (i : 0 < S) : h D ≤ 3*S*(1+l/3) := by
  have f : (((1+l/3).toNat:ℕ):ℤ) = 1+l/3 := by omega
  rw [← f]
  exact t.positive_steps g i _ (by omega)

theorem Restrictions.zero_bound (t : Restrictions h cost) (g : D.Frame l 0 k)
    (a : 0 ≤ l) : h D ≤ 1+l/6 := by
  have := t.zero_steps g (1+l/6).toNat (by omega)
  omega

end
end EPI.Tail
