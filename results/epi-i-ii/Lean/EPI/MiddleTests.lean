import EPI.MiddleSpeed
import EPI.TailUniform

/-! Integral tests for the middle range of Paper I. These check the two powers, reduced speed,
(11.2), both small exponents and both elementary tests. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

instance (l S h : ℤ) : Decidable (Adjoint l S h) := by unfold Adjoint; infer_instance
instance (l S k y : ℤ) : Decidable (Elementary l S k y) := by unfold Elementary; infer_instance

def admissible (a b p q : ℕ) : Prop :=
  2 ≤ a ∧ 2 ∣ a ∧ 2 ≤ b ∧ b < q ∧ p.Coprime q ∧
  q < 3*p ∧ 2*p < q ∧ a*q < 2*p*b ∧ 2*p*b < 2*(a-1)*q

instance (a b p q : ℕ) : Decidable (admissible a b p q) := by unfold admissible; infer_instance

def exponentTests (d m b : ℤ) : Prop :=
  3 ≤ linearJ d m b ∧ linearJ d m b + 2 ≤ 17000 ∧ b ≤ 10*linearJ d m b

instance (d m b : ℤ) : Decidable (exponentTests d m b) := by unfold exponentTests; infer_instance

def costs (d m a b j : ℤ) : Prop :=
  a+3 ≤ tf d m a b ∧ 0 < ts d m a b ∧
  (0 ≤ fast d m a j ∧ fast d m a j ≤ a) ∧
  (0 ≤ 2*slow d m a b j ∧ 2*slow d m a b j < b) ∧
  0 ≤ 2*(ts d m a b-slow d m a b j) ∧ 2*(ts d m a b-slow d m a b j) < b+1

instance (d m a b j : ℤ) : Decidable (costs d m a b j) := by unfold costs; infer_instance

def residualTests (d m a b : ℤ) : Prop :=
  Elementary (ell d m a-4) (s d m a b-14) (κ d m a b-11) (H d m) ∧
  Elementary (ell d m a) (s d m a b-3) (κ d m a b-1) (H d m+δ d m a b-ts d m a b)

instance (d m a b : ℤ) : Decidable (residualTests d m a b) := by unfold residualTests; infer_instance

def baseCheck (d m a b p q : ℕ) : Bool :=
  decide (admissible a b p q) && decide (exponentTests d m b) &&
  decide (costs d m a b (evaluate b q p p)) && decide (residualTests d m a b)

variable {d m a b p q : ℕ}

theorem bounds (r : admissible a b p q) :
    (1/3 < (speed p q:ℝ) ∧ (speed p q:ℝ) < 1/2) ∧
      (a:ℝ)/2 < (speed p q:ℝ)*b ∧ (speed p q:ℝ)*b < (a:ℝ)-1 := by
  obtain ⟨i,_,_,w,_,g,j,v,t⟩ := r
  have u : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have f : (q:ℝ) < 3*p := by exact_mod_cast g
  have x : 2*(p:ℝ) < q := by exact_mod_cast j
  have y : (a:ℝ)*q < 2*p*(b:ℝ) := by exact_mod_cast v
  have k : 2*(p:ℝ)*b < 2*((a:ℝ)-1)*q := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (show 1 ≤ a by omega)]
    exact_mod_cast t
  rw [cast_speed,div_mul_eq_mul_div,lt_div_iff₀ u,div_lt_iff₀ u,
    lt_div_iff₀ u,div_lt_iff₀ u]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem short {d m b : ℤ} (e : exponentTests d m b) : ShortSpan d m b := by
  intro n h
  unfold exponentTests linearJ at e
  unfold linearJ
  omega

theorem tests (r : baseCheck d m a b p q = true) :
    Parameters d m a b (speed p q) ∧ ShortSpan d m b := by
  simp only [baseCheck,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨⟨u,g⟩,c⟩,f⟩ := r
  have t := bounds u
  obtain ⟨i,j,l,h,w,_⟩ := u
  have z : 0 < q := by omega
  obtain ⟨y,k,x,b₁,b₂⟩ := c
  refine ⟨⟨by exact_mod_cast j,by exact_mod_cast i,by exact_mod_cast l,?_,t.1,t.2,?_,
    ⟨Or.inl f.1,Or.inl f.2⟩⟩,short g⟩
  · rw [denominator z w,Int.toNat_natCast]
    exact h
  · rw [sum_exact z]
    exact ⟨y,k,x,b₁,b₂⟩

end
end EPI.Tail.Middle
