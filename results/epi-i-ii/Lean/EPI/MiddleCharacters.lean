import EPI.MiddleGapCount

/-! Restore the scalar character of the long branches. Its parity can exchange the long ends and
shift their bounds by opposite integers. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line

def phase (r : Row) := (r.n:ℝ)/4+((r.m%2:ℕ):ℝ)/2

def Characters (r : Row) (P : Fin 3 → ℕ → ℤ) (l s : ℝ) : Prop :=
  0 < l ∧ l < 1 ∧ 0 < s ∧ s < 1 ∧ ∀ i, i < r.a →
    Strict (phase r+l*r.j i/2) (P 0 i) ∧ Strict (-phase r+l*r.j i/2) (P 1 i) ∧
    Strict ((9-(liftAt r.m:ℝ))*r.n/2+(1-s)*r.j i/2) (P 2 i) ∧
    Strict ((liftAt r.m:ℝ)*r.n/2-s*r.j i/2) (right r i)

def Realization (r : Row) (P : Fin 3 → ℕ → ℤ) :=
  total P = total (poles r) ∧ ∀ ε, 0 < ε → ε ≤ radius r →
    Characters r P (r.slope+ε) (r.shortSlope+ε)

variable {r : Row} {P : Fin 3 → ℕ → ℤ}

theorem quarter (u : Ready r) :
    ∃ k : ℤ, phase r = 1/4+k ∨ phase r = -1/4+k := by
  have h : ∃ k : ℤ, (r.n:ℤ)+2*(r.m%2:ℕ) = 1+4*k ∨
      (r.n:ℤ)+2*(r.m%2:ℕ) = -1+4*k := by
    refine ⟨((r.n:ℤ)+2*(r.m%2:ℕ)+1)/4,?_⟩
    have := u.size
    have := u.even
    unfold Row.n
    omega
  obtain ⟨k,t⟩ := h
  refine ⟨k,?_⟩
  unfold phase
  rcases t with t|t
  · left
    have e := congrArg (fun x : ℤ => (x:ℝ)) t
    simp only [Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at e
    linarith only [e]
  · right
    have e := congrArg (fun x : ℤ => (x:ℝ)) t
    simp only [Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_neg] at e
    linarith only [e]

theorem move {x y : ℝ} {m : ℤ} (h : Strict x m) (k : ℤ) (e : y = x+k) :
    Strict y (m+k) := by
  rw [e]
  unfold Strict at *
  push_cast
  constructor <;> linarith only [h]

def translate (r : Row) (x y : Fin 3) (k : ℤ) (j : Fin 3) (i : ℕ) :=
  if j = 0 then poles r x i + k else if j = 1 then poles r y i + -k else poles r 2 i

theorem translate_eq {x y : Fin 3} (k : ℤ)
    (h : ∀ i, poles r x i + poles r y i = poles r 0 i + poles r 1 i) :
    total (translate r x y k) = total (poles r) := by
  funext i
  simp [total,Fin.sum_univ_succ,translate]
  have := h i
  omega

theorem realize (u : Ready r) : ∃ P, Realization r P := by
  obtain ⟨k,h|h⟩ := quarter u
  · refine ⟨translate r 0 1 k,translate_eq _ (fun _ => rfl),?_⟩
    intro ε t z
    obtain ⟨a,b,c,d,f⟩ := values u t z
    refine ⟨a,b,c,d,?_⟩
    intro i w
    obtain ⟨p,q,g⟩ := f i w
    refine ⟨move p k ?_,move q (-k) ?_,g⟩ <;> rw [h] <;> push_cast <;> ring
  · refine ⟨translate r 1 0 k,translate_eq _ (fun _ => add_comm _ _),?_⟩
    intro ε t z
    obtain ⟨a,b,c,d,f⟩ := values u t z
    refine ⟨a,b,c,d,?_⟩
    intro i w
    obtain ⟨p,q,g⟩ := f i w
    refine ⟨move q k ?_,move p (-k) ?_,g⟩ <;> rw [h] <;> push_cast <;> ring

end One

end
end EPI.Tail.Middle
