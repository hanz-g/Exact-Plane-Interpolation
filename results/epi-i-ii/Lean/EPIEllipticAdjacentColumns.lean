import EPIEllipticShortRuns
import EPIEllipticEndpointBound

/-! The only possible entry beyond the diagonal is from the preceding block in a run of length two. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}


def prev (i : Fin (n+1)) : Fin (n+1) := ⟨i.val-1,by omega⟩

def Second (N : ℤ) (l : ℕ → ℤ) (i : Fin (n+1)) : Prop :=
  0 < i.val ∧ weight N l (prev i).val = weight N l i.val

def Tied (N : ℤ) (l : ℕ → ℤ) (i : Fin (n+1)) : Prop :=
  Even (weight N l i.val)

def len (l : ℕ → ℤ) (i : Fin (n+1)) := (l i.val).toNat

theorem Second.lt (e : Second N l i) : (prev i).val < i.val :=
  Nat.sub_lt e.1 (by decide)

theorem Second.same (e : Second N l i) : Tied N l (prev i) ↔ Tied N l i := by
  unfold Tied
  rw [e.2]

theorem Second.first (e : Second N l i) (b : Balanced n h l) :
    ¬ Second N l (prev i) := by
  intro r
  have g := b.short (N:=N) (r.lt.trans e.lt).le (Nat.le_of_lt_succ i.isLt) (r.2.trans e.2)
  have := r.lt
  have := e.lt
  omega

theorem Second.len_eq (e : Second N l i) (b : Balanced n h l) :
    len l (prev i) = len l i + 1 := by
  have a := b.positive _ (Nat.le_of_lt_succ i.isLt)
  obtain ⟨g,u⟩ := e
  unfold weight at u
  have r : (prev i).val = i.val-1 := rfl
  have : l (prev i).val = l i.val + 1 := by omega
  unfold len
  omega

theorem Balanced.tied_rev (b : Balanced n h l) (e : 2*N = n+h) :
    Tied N l i.rev ↔ Tied N l i := by
  unfold Tied
  rw [show i.rev.val = n-i.val by simp,b.reflected (Nat.le_of_lt_succ i.isLt) e,even_neg]

open scoped Classical

def column (N : ℤ) (l : ℕ → ℤ) (ξ : K) (p : Fin (n+1) → K[X]) (i : Fin (n+1)) : K[X] :=
  if Second N l i then joined (i.val*ξ) (p (prev i)) (p i) else p i

def value (N : ℤ) (l : ℕ → ℤ) (ξ : K) (p : Fin (n+1) → K[X]) (i : Fin (n+1)) : K :=
  if Tied N l i then (column N l ξ p i).eval (len l i : K) else 0

end
end EPI.Elliptic
