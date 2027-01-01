import EPI.TailSize

/-! Adjunction in I (11.5). A factorization removes the subdivision into s=4, s=5..10 and s≥11. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

def Adjoint (l S h : ℤ) : Prop :=
  3*|h|≤l ∧ -3*S≤h ∧ h^2<2*l*S ∧ (h≤0 ∨ 9*h^2≤8*l*S ∨ h^2+6*S*h≤2*l*S)

theorem square_envelope {C S h : ℤ} (i : 1 ≤ S) (j : S ≤ C^2) (b : |h| ≤ C + S) :
    h^2 ≤ (C+1)^2*S := by
  have u : |h|^2 ≤ (C+S)^2 := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at u
  nlinarith only [u,mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr j)]

theorem uniform_adjoint {C S h l : ℤ} (i : 1 ≤ S) (j : S ≤ C^2)
    (b : |h| ≤ C+S) (u : 3*(C+S) ≤ l) (g : -3*S ≤ h)
    (r : 9*(C+1)^2 < 8*l) : Adjoint l S h := by
  have f : 9*h^2 < 8*l*S := by
    linarith only [square_envelope i j b,mul_lt_mul_of_pos_right r (show 0 < S by omega)]
  exact ⟨by omega,g,by linarith only [f,sq_nonneg h],Or.inr (Or.inl f.le)⟩

variable {d m a b : ℤ}

theorem Data.adjoint (p : Data d m a b) (i : 3 < s d m a b) :
    Adjoint (ell d m a) (s d m a b-3) (κ d m a b) := by
  have g := p.choice.ok.resolve_left (not_le.mpr i)
  have v := p.auxiliary.2.1
  have u := p.round_bound
  unfold t width bound at u
  have y : (3:ℝ) < s d m a b := by exact_mod_cast i
  have r := p.ell_bounds
  split at u
  · have x : |(κ d m a b:ℝ)| < 21 + ((s d m a b:ℝ)-3) := by
      rw [abs_lt]; constructor <;> linarith
    have t : |κ d m a b| < 21 + (s d m a b-3) := by exact_mod_cast x
    apply uniform_adjoint (C:=20) (g:=g)
    all_goals norm_num; omega
  next long =>
    have x : |(κ d m a b:ℝ)| < 34 + ((s d m a b:ℝ)-3) := by
      rw [abs_lt]; constructor <;> linarith
    have t : |κ d m a b| < 34 + (s d m a b-3) := by exact_mod_cast x
    have q := r.2 (le_of_not_gt long)
    apply uniform_adjoint (C:=33) (g:=g)
    all_goals norm_num; omega

end
end EPI.Tail
