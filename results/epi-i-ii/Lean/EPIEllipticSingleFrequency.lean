import EPIEllipticTopJets
import EPIEllipticLimitDeterminant

/-! Entry of a single minimal frequency on a jet. The two highest Taylor coefficients suffice. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

open Polynomial
variable {K : Type*} [Field K] {Λ ξ : K}
variable {n : ℕ} {h N : ℤ} {l : ℕ → ℤ} {i : Fin (n+1)}

open scoped Classical
variable {p : Fin (n+1) → K[X]}
variable {d j : ℕ}

def mode (N : ℤ) (l : ℕ → ℤ) (ξ : K) (r : Index n l) (d : ℕ) (v : ℤ) : K :=
  if r.1.val ≤ d ∧ weight N l r.1 = weight N l d then
    jet ξ d r.1 * (v:K)^r.2.val else 0

theorem encode_single (r : Index n l) (i : Fin (n+1)) (x : K) :
    (encode K n l (Pi.single r 1) i).eval x =
    if i = r.1 then x ^ r.2.val else 0 := by
  obtain ⟨j,k⟩ := r
  rw [encode_apply]
  by_cases t : i=j
  · subst i
    rw [sum_eq_single k]
    · simp [eval_monomial]
    · intro a _ e
      rw [Pi.single_eq_of_ne (show (⟨j,a⟩ : Index n l) ≠ ⟨j,k⟩ by simpa using e),map_zero]
    · simp
  · have g (a : Fin (len l i)) : (⟨i,a⟩ : Index n l) ≠ ⟨j,k⟩ :=
      fun w => t (Sigma.mk.inj w).1
    simp [g,t]

theorem column_mode (b : Balanced n h l) (r : Index n l) (i : Fin (n+1)) (v : ℤ) :
    (column N l ξ (encode K n l (Pi.single r 1)) i).eval (v:K) =
    mode N l ξ r i v := by
  have c : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  by_cases t : i = r.1
  · rw [mode,← congrArg Fin.val t,ite_eq_left (by simp),jet_top,one_mul]
    by_cases a : Second N l i
    · have u : prev i ≠ r.1 := by rw [← t]; exact Fin.ne_of_val_ne a.lt.ne
      rw [column,ite_eq_left a,joined_eval,encode_single,encode_single,
        ite_eq_left t,ite_eq_right u,mul_zero,add_zero]
    rw [column,ite_eq_right a,encode_single,ite_eq_left t]
  by_cases g : r.1.val ≤ i.val ∧ weight N l r.1.val = weight N l i.val
  · have u := b.short g.1 c g.2
    have e : r.1.val ≠ i.val := fun x => t (Fin.ext x.symm)
    have p : prev i = r.1 := Fin.ext (by simp only [prev]; omega)
    have a : Second N l i := ⟨by omega,by rw [p,g.2]⟩
    rw [mode,ite_eq_left g,column,ite_eq_left a,joined_eval,encode_single,encode_single,
      ite_eq_right t,ite_eq_left p,zero_add,← congrArg Fin.val p]
    rw [show (prev i).val = i.val-1 by rfl,jet_second ξ a.1]
  · rw [mode,ite_eq_right g]
    by_cases a : Second N l i
    · have e : prev i ≠ r.1 := fun w => g (w ▸ ⟨a.lt.le,a.2⟩)
      rw [column,ite_eq_left a,joined_eval,encode_single,encode_single,
        ite_eq_right t,ite_eq_right e,mul_zero,add_zero]
    rw [column,ite_eq_right a,encode_single,ite_eq_right t]

end
end EPI.Elliptic
