import EPI.MiddleWindow
import EPI.TailCriteria

/-! One line of the finite witness file. Codes 0 to 4 correspond to sextic, uniform/uniform, uniform/direct, direct/uniform and direct/direct. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

structure Row where
  m : ℕ
  d : ℕ
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ

namespace Row

def validStrip (r : Row) : Bool :=
  decide (0 < r.m ∧ 10*r.m^2 < r.d^2 ∧ (r.d+3)^2 < 10*(r.m+1)^2)

def skip (r : Row) : Bool := r.a == 0

def valid (r : Row) : Bool :=
  r.validStrip && if r.skip then
    decide (r.m < 8184 ∧ r.b = 0 ∧ r.p = 0 ∧ r.q = 0)
  else baseCheck r.d r.m r.a r.b r.p r.q

def lower (r : Row) : Bool :=
  let Q₀ := Q r.a r.q
  let s := U r.a r.b r.p r.q
  decide (237*r.a ≤ 100*r.b ∧ 2*r.q ≤ 5*r.p ∧ 0 < s ∧ 15*s ≤ Q₀ ∧
    1000*D r.d r.m r.a r.b r.p r.q ≤ 1680*Q₀)

def upper (r : Row) : Bool :=
  let Q₀ := Q r.a r.q
  let s := U r.a r.b r.p r.q
  let d := D r.d r.m r.a r.b r.p r.q
  decide (2370*r.a ≤ 1000*r.b ∧ 1000*r.b ≤ 2412*r.a ∧
    Q₀ ≤ 100*s ∧ 15*s ≤ Q₀ ∧ 1000*(T r.a r.b r.q+s) ≤ 2472*Q₀ ∧
    1522*Q₀ ≤ 1000*d ∧ 1000*d ≤ 1800*Q₀)

def code (r : Row) : ℕ :=
  if r.skip then 0 else if r.lower then (if r.upper then 1 else 2)
    else (if r.upper then 3 else 4)

variable {r : Row}

theorem strip (u : r.valid = true) : Strip r.d r.m := by
  have ⟨i,j,k⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp u).1
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast i,by exact_mod_cast j,by exact_mod_cast k⟩

theorem base (u : r.valid = true) (v : r.skip = false) :
    baseCheck r.d r.m r.a r.b r.p r.q = true := by
  simpa only [valid,v,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] using
    (Bool.and_eq_true_iff.mp u).2

theorem skipped (u : r.valid = true) (v : r.skip = true) : r.m < 8184 := by
  have t := (Bool.and_eq_true_iff.mp u).2
  rw [ite_eq_left v] at t
  exact (of_decide_eq_true t).1

theorem single (u : r.valid = true) (c : r.code = 1) : Single r.d r.m := by
  have h : r.skip = false ∧ r.lower = true ∧ r.upper = true := by
    unfold code at c
    split_ifs at c <;> simp_all
  have t := base u h.1
  have i := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1).1
  have j : joint r.d r.m r.a r.b r.p r.q := by
    have a := of_decide_eq_true h.2.1
    have b := of_decide_eq_true h.2.2
    exact ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,b.2.2.2.2.2.1,a.2.2.2.2⟩
  obtain ⟨e,s⟩ := tests t
  exact ⟨r.a,r.b,speed r.p r.q,⟨e,window (of_decide_eq_true i) j⟩,s⟩

end Row

end
end EPI.Tail.Middle
