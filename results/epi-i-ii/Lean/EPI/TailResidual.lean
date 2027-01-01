import EPI.TailZero

/-! The two section budgets of I §11. Elementary is the finite test. The extra alternatives use restriction in positive degree or alternating degree zero. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

def H (d m : ℤ) := max 0 (χ d m)

def Elementary (l S k h : ℤ) : Prop := 0 ≤ h ∧
  (S < 0 ∨ l < 0 ∨ S = 0 ∧ (0 < k ∨ 1+l/3 ≤ h) ∨
    0 < S ∧ 0 < l ∧ Adjoint l S (k+1) ∧ index l S k ≤ h)

def Residual (l S k h : ℤ) : Prop := Elementary l S k h ∨
  (0 ≤ l ∧ S = 0 ∧ 1+l/6 ≤ h) ∨ (0 ≤ l ∧ 0 < S ∧ 3*S*(1+l/3) ≤ h)

def Residuals (d m a b : ℤ) :=
  Residual (ell d m a-4) (s d m a b-14) (κ d m a b-11) (H d m) ∧
  Residual (ell d m a) (s d m a b-3) (κ d m a b-1) (H d m + δ d m a b - ts d m a b)

theorem H_nonneg (d m : ℤ) : 0 ≤ H d m := le_max_left _ _
theorem chi_le (d m : ℤ) : χ d m ≤ H d m := le_max_right _ _

theorem residual_neg {l S k h : ℤ} (g : S < 0) (r : 0 ≤ h) : Residual l S k h :=
  Or.inl ⟨r,Or.inl g⟩

variable {d m a b : ℤ}

theorem Data.fast_allowance (p : Data d m a b) (g : 14 ≤ s d m a b) :
    (s d m a b-14+1)*(ell d m a-1) < χ d m := by
  have u := p.choice.inside.2
  have l : 0 < scale m := by linarith only [p.scale_pos]
  have c := mul_lt_mul_of_pos_right u l
  rw [sub_mul,p.center_eq] at c
  have f : 14 ≤ (s d m a b:ℝ) := by exact_mod_cast g
  have j : (s d m a b:ℝ) ≤ 34 := by exact_mod_cast p.auxiliary.2.1
  have t := mul_lt_mul_of_pos_left p.base.2 (show 0 < (s d m a b:ℝ)-14+1 by linarith)
  have r : ((s d m a b:ℝ)-14+1)*((ell d m a:ℝ)-1) < χ d m := by
    linarith only [c,t,j,p.scale_pos]
  exact_mod_cast r

theorem Data.fast_residual (p : Data d m a b) :
    Residual (ell d m a-4) (s d m a b-14) (κ d m a b-11) (H d m) := by
  rcases lt_or_ge (s d m a b) 14 with j|j
  · exact residual_neg (by omega) (H_nonneg ..)
  have i := p.fast_allowance j
  have c := chi_le d m
  have l := p.ell_bounds.1
  rcases j.eq_or_lt with g|g
  · rw [← g] at i ⊢
    norm_num at i
    exact Or.inl ⟨H_nonneg ..,Or.inr (Or.inr (Or.inl ⟨rfl,Or.inr (by omega)⟩))⟩
  refine Or.inr (Or.inr ⟨by omega,by omega,?_⟩)
  have t := mul_le_mul_of_nonneg_left
    (show 3*(1+(ell d m a-4)/3) ≤ ell d m a-1 by omega)
    (show 0 ≤ s d m a b-14 by omega)
  linarith only [t,i,c,l]

theorem Data.slow_residual (p : Data d m a b) :
    Residual (ell d m a) (s d m a b-3) (κ d m a b-1) (H d m + δ d m a b - ts d m a b) := by
  have y : (ts d m a b:ℝ) < δ d m a b := by
    linarith only [p.size.total.1,p.size.slowDegree.2,p.scale_pos]
  have w : ts d m a b < δ d m a b := by exact_mod_cast y
  have l := p.ell_bounds.1
  have j := H_nonneg d m
  have r : 0 ≤ H d m + δ d m a b - ts d m a b := by omega
  rcases lt_trichotomy (s d m a b) 3 with t|t|t
  · exact residual_neg (by omega) r
  · exact Or.inr (Or.inl ⟨by omega,by omega,by have := p.zero_allowance t; omega⟩)
  refine Or.inl ⟨r,Or.inr (Or.inr (Or.inr ⟨by omega,by omega,?_,?_⟩))⟩
  · rw [sub_add_cancel]
    exact p.adjoint t
  · rw [slow_target]
    have := chi_le d m
    omega

theorem Data.residuals (p : Data d m a b) : Residuals d m a b :=
  ⟨p.fast_residual,p.slow_residual⟩

end
end EPI.Tail
