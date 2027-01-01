import EPI.MiddleRow
import EPI.MomentSort

/-! Integer pole bounds at the nominal lower slopes and infinitesimally increased upper slopes. Only a is required to be even. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace Row

def n (r : Row) := r.a-1
def deg (r : Row) := e r.d r.m
def den (r : Row) := Q r.a r.q
def sig (r : Row) := U r.a r.b r.p r.q
def lam (r : Row) := T r.a r.b r.q+r.sig-r.den
def j (r : Row) (i : ℕ) := 2*(i:ℤ)-r.n

def quota (r : Row) (i : ℕ) : ℤ := max 0 ((r.b:ℤ)-((r.q*(i+1)/r.p:ℕ):ℤ))

def lowL (r : Row) (i : ℕ) :=
  let v := r.lam*r.j i
  let w := r.den*r.n
  (v+w)/(4*r.den)+(v-w)/(4*r.den)+(16*w+2*(r.den-r.sig)*r.j i)/(4*r.den)

def lowR (r : Row) (i : ℕ) :=
  (2*r.n*r.den-2*r.sig*r.j i)/(4*r.den)

def lowT (r : Row) := capacity r.n r.deg r.lowL r.quota

def highL (r : Row) (i : ℕ) :=
  let v := r.lam*r.j i-(if r.j i < 0 then 1 else 0)
  (v+r.den)/(4*r.den)+(v-r.den)/(4*r.den)+
    (2*(r.den-r.sig)*r.j i-(if 0 < r.j i then 1 else 0))/(4*r.den)

def highR (r : Row) (i : ℕ) :=
  (18*r.n*r.den-2*r.sig*r.j i-(if 0 < r.j i then 1 else 0))/(4*r.den)

def highT (r : Row) (i : ℕ) := r.deg+2+r.highL i-r.quota (r.n-i)
def highDegree (r : Row) (i : ℕ) := r.deg+1+r.highL i+r.highR i

def Slopes (r : Row) : Prop :=
  0 < r.sig ∧ r.sig < r.den ∧ 0 < r.lam ∧ r.lam < 2*r.den

instance (r : Row) : Decidable r.Slopes := by unfold Slopes; infer_instance

def Lower (r : Row) : Prop := Dominates r.a r.lowR r.lowT
def Upper (r : Row) : Prop :=
  (∀ i, i < r.a → -1 ≤ r.highDegree i) ∧ Dominates r.a (fun i => -r.highR i) r.highT

def Fast (r : Row) : Prop := r.Slopes ∧ (r.lower = true ∨ r.Lower) ∧ (r.upper = true ∨ r.Upper)

def atIndex (c i : ℕ) := (c >>> (10*i)) % 1024

def lowerCheck (r : Row) (x : ℕ) := matchAt r.a r.lowR r.lowT (atIndex x)
def upperCheck (r : Row) (y : ℕ) :=
  EPI.Moment.scan (fun i => decide (-1 ≤ r.highDegree i)) r.a &&
  matchAt r.a (fun i => -r.highR i) r.highT (atIndex y)

def fastCheck (r : Row) (x y : ℕ) := decide r.Slopes &&
  (r.lower || r.lowerCheck x) && (r.upper || r.upperCheck y)

theorem fast_sound {r : Row} {x y : ℕ} (h : r.fastCheck x y = true) : r.Fast := by
  simp only [fastCheck,upperCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2.imp_right match_sound,h.2.imp_right ?_⟩
  exact fun t => ⟨fun _ i => of_decide_eq_true (scanned t.1 i),match_sound t.2⟩

end Row

end
end EPI.Tail.Middle
