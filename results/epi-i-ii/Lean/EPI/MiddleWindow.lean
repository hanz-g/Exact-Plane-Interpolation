import EPI.MiddleTests

/-! Denominator clearing for the joint genus-two window. The two scaled offsets are integers even when the degree e is negative. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

def Q (a q : ℕ) : ℤ := (q:ℤ)*a^2
def T (a b q : ℕ) : ℤ := (b:ℤ)*a*q
def R (b p : ℕ) : ℤ := (p:ℤ)*b^2
def U (a b p q : ℕ) := T a b q - R b p
def D (d m a b p q : ℕ) := 2*e d m*Q a q + (9*Q a q-R b p)*((a:ℤ)-1)

def joint (d m a b p q : ℕ) : Prop :=
  2370*a ≤ 1000*b ∧ 1000*b ≤ 2412*a ∧
  Q a q ≤ 100*U a b p q ∧ 15*U a b p q ≤ Q a q ∧
  1000*(T a b q+U a b p q) ≤ 2472*Q a q ∧
  1522*Q a q ≤ 1000*D d m a b p q ∧ 1000*D d m a b p q ≤ 1680*Q a q

instance (d m a b p q : ℕ) : Decidable (joint d m a b p q) := by unfold joint; infer_instance

variable {d m a b p q : ℕ}

theorem scale_pos (a0 : 0 < a) (q0 : 0 < q) : 0 < (Q a q:ℝ) := by
  unfold Q
  push_cast
  positivity

theorem scaled (a0 : 0 < a) (q0 : 0 < q) (d m b p : ℕ) :
    τ a b * (Q a q:ℝ) = T a b q ∧
    σ a b (speed p q) * (Q a q:ℝ) = U a b p q ∧
    2*Δ d m a b (speed p q) * (Q a q:ℝ) = D d m a b p q := by
  have v : 0 < (a:ℝ) := by exact_mod_cast a0
  have u : 0 < (q:ℝ) := by exact_mod_cast q0
  unfold Δ σ mass τ D U T R Q
  rw [cast_speed]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem window (w : admissible a b p q) (u : joint d m a b p q) :
    Window d m a b (speed p q) := by
  have a0 : 0 < a := by have := w.1; omega
  have q0 : 0 < q := by have := w.2.2.2.1; omega
  have v : (0:ℝ) < a := by exact_mod_cast a0
  have h := scale_pos a0 q0
  obtain ⟨x,y,r⟩ := scaled a0 q0 d m b p
  obtain ⟨i,j,k,l,f,g,t⟩ := u
  have i' : 2370*(a:ℝ) ≤ 1000*b := by exact_mod_cast i
  have j' : 1000*(b:ℝ) ≤ 2412*a := by exact_mod_cast j
  have k' : (Q a q:ℝ) ≤ 100*U a b p q := by exact_mod_cast k
  have l' : 15*(U a b p q:ℝ) ≤ Q a q := by exact_mod_cast l
  have f' : 1000*((T a b q:ℝ)+U a b p q) ≤ 2472*Q a q := by exact_mod_cast f
  have g' : 1522*(Q a q:ℝ) ≤ 1000*D d m a b p q := by exact_mod_cast g
  have t' : 1000*(D d m a b p q:ℝ) ≤ 1680*Q a q := by exact_mod_cast t
  constructor
  · unfold τ
    push_cast
    rw [le_div_iff₀ v,div_le_iff₀ v]
    constructor <;> linarith only [i',j']
  · constructor <;> apply (mul_le_mul_iff_left₀ h).mp <;> linarith only [k',l',y]
  · apply (mul_le_mul_iff_left₀ h).mp
    linarith only [f',x,y]
  · constructor <;> apply (mul_le_mul_iff_left₀ h).mp <;> linarith only [g',t',r]

end
end EPI.Tail.Middle
