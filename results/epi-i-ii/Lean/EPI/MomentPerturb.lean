import EPI.TailWindow

/-! An exact open interval for each perturbed floor. This controls ties and certifies that the new pole order is not integral. -/

namespace EPI.Moment
noncomputable section
set_option autoImplicit false
open Finset

def Strict (x : ℝ) (k : ℤ) : Prop := (k:ℝ) < x ∧ x < (k:ℝ)+1

theorem Strict.floor {x : ℝ} {k : ℤ} (h : Strict x k) : ⌊x⌋ = k :=
  Int.floor_eq_iff.mpr ⟨h.1.le,h.2⟩

theorem Strict.not_integer {x : ℝ} {k : ℤ} (h : Strict x k) (j : ℤ) : x ≠ j := by
  rintro rfl
  unfold Strict at h
  have e : k < j ∧ j < k+1 := by exact_mod_cast h
  omega

variable {x d j : ℤ} {t : ℝ}

theorem between (e : 0 < d) (g : (x:ℝ) < t) (h : t < (x:ℝ)+1) :
    Strict (t/d) (x/d) := by
  have r : (0:ℝ)<d := by exact_mod_cast e
  have u : (↑(x/d):ℝ)*d ≤ x := by exact_mod_cast Int.ediv_mul_le x e.ne'
  have v : (x:ℝ)+1 ≤ (↑(x/d)+1:ℝ)*d := by
    exact_mod_cast (show x+1 ≤ (x/d+1)*d from Int.lt_ediv_add_one_mul_self x e)
  exact ⟨(lt_div_iff₀ r).mpr (u.trans_lt g),(div_lt_iff₀ r).mpr (h.trans_le v)⟩

theorem perturb (u : 0 < d) (b : 0 < t) (w : |t*j| < 1) (n : j ≠ 0) (x : ℤ) :
    Strict (((x:ℝ)+t*j)/d) ((x-(if j < 0 then 1 else 0))/d) := by
  rw [abs_lt] at w
  split
  next h =>
    have v : (j:ℝ) < 0 := by exact_mod_cast h
    apply between u <;> push_cast <;> linarith only [w,mul_neg_of_pos_of_neg b v]
  next h =>
    have v : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    rw [sub_zero]
    apply between u <;> linarith only [w,mul_pos b v]

end
end EPI.Moment
