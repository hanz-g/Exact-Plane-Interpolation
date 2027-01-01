import EPI.MiddleRecount
import EPI.MomentApplication

/-! One family of signed pole bounds. The two long ends merge by half-spacing and the two short ends have integral complementary sum before taking floors. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line

def sign (r : Row) (i : ℕ) : ℤ := if r.j i < 0 then 1 else 0

def right (r : Row) (i : ℕ) :=
  (liftAt r.m*(r.n:ℤ)*r.den-r.sig*r.j i-(if 0 < r.j i then 1 else 0))/(2*r.den)

def long (r : Row) (i : ℕ) (d : ℤ) :=
  (r.lam*r.j i + d - sign r i)/(4*r.den)

def short (r : Row) (i : ℕ) := 4*(r.n:ℤ)+i-1-right r (r.n-i)

def poles (r : Row) (j : Fin 3) (i : ℕ) : ℤ :=
  if j = 0 then long r i r.den else if j = 1 then long r i (-r.den) else short r i

def cut (r : Row) (i : ℕ) :=
  (r.lam*r.j i+r.den-sign r i)/(2*r.den)

structure Ready (r : Row) : Prop where
  size : 0 < r.a
  small : r.a < 4095
  even : 2 ∣ r.a
  slopes : r.Slopes
  start : 0 < startB r
  initial : 0 < startF r
  packed : comparePacks r.a (2*h r+2) (B r) (Y r) = true

variable {r : Row} {i : ℕ}

theorem ready (v : valid r = true) : Ready r := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨a,b,c,d,e,f⟩,g⟩ := v
  exact ⟨a,b,c,d,e,f,g⟩

theorem Ready.den (u : Ready r) : 0 < r.den := u.slopes.1.trans u.slopes.2.1

theorem reverse_j (w : i < r.a) : r.j (r.n-i) = -r.j i := by
  unfold Row.j Row.n
  omega

theorem right_rev (w : i < r.a) :
    right r (r.n-i) =
      (liftAt r.m*(r.n:ℤ)*r.den+r.sig*r.j i-sign r i)/(2*r.den) := by
  simp only [right,reverse_j w,mul_neg,sub_neg_eq_add,neg_pos,sign]

theorem long_pair (u : Ready r) (i : ℕ) :
    long r i r.den + long r i (-r.den) = cut r i - 1 := by
  have d : 0 < 2*r.den := mul_pos (by decide) u.den
  let x := r.lam*r.j i+r.den-sign r i
  have e : r.lam*r.j i+ -r.den-sign r i = x-1*(2*r.den) := by unfold x; ring
  unfold long cut
  rw [e,show 4*r.den = 2*r.den*2 by ring,← Int.ediv_ediv_of_nonneg d.le,
    ← Int.ediv_ediv_of_nonneg d.le,Int.sub_mul_ediv_right x 1 d.ne']
  change x/(2*r.den)/2 + (x/(2*r.den)-1)/2 = x/(2*r.den)-1
  omega

theorem total_eq (u : Ready r) (i : ℕ) :
    total (poles r) i = cut r i + 4*r.n+i-2-right r (r.n-i) := by
  have e : total (poles r) i = long r i r.den+(long r i (-r.den)+short r i) := by
    simp [total,Fin.sum_univ_succ,poles]
  rw [e,← add_assoc,long_pair u,short]
  ring

theorem decrease (u : Ready r) : Decreasing r.a (right r) := by
  intro i j v _
  have e : r.j i ≤ r.j j := by unfold Row.j; omega
  have g := mul_le_mul_of_nonneg_left e u.slopes.1.le
  unfold right
  apply Int.ediv_le_ediv (mul_pos (by decide) u.den)
  split_ifs <;> omega

end One

end
end EPI.Tail.Middle
