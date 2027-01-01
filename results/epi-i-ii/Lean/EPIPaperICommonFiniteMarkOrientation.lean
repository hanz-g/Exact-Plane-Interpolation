import EPIPaperIActualOriginalNativeSignedEndpointScalar
import EPIPaperICommonAbsoluteCriterion
import EPIPaperICommonFiniteMarkShortExchange

/-! The actual short exchange preserves the fast order and works for all degrees. -/

namespace EPI.Elliptic.FiniteMark
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Marked
open EPI.Mixed Finset
open scoped Classical
variable {D : Coble.Div} {n : ℕ} {σ : Fin 9 → Fin 9}
  {a b c d : Fld} {z : ℝ} {e : ℤ}


section
/-! Identify the paper's original node indices with the actual nine conductor labels and the fast slots. -/
open FastCurve Matrix FirstNormalNativeConductor
open EPI.Mixed.Effective EPI.Incidence.Coble.TwoWeights.Applications
open FirstNormalNativeConductor (actualOriginalFiniteMarkLabel actual_original_finite_mark_label_succ)
variable {m : Ten → ℤ} {j : Row} {d : ℤ}

def indexTable : Fin 9 → Ten := ![8,2,3,9,5,6,4,7,1]

theorem actual_index (i : Fin 9) : (actualOriginalFiniteMarkLabel i).succ = indexTable i := by
  rw [actual_original_finite_mark_label_succ]
  apply reordered.injective
  rw [ordered_index]
  fin_cases i <;> rfl

def reverseShort : Equiv.Perm Ten := Equiv.swap 5 6

theorem swap_marks (m : Ten → ℤ) (d : ℤ) (i : Fin 9) :
    marks (d,m ∘ reverseShort) actualOriginalFiniteMarkLabel i = marks (d,m) actualOriginalFiniteMarkLabel (swap i) := by
  rw [marks,marks,actual_index,actual_index]
  fin_cases i <;> rfl

theorem short_distinct (t : CapOrder m) :
    marks (d,m) actualOriginalFiniteMarkLabel 5 ≠ marks (d,m) actualOriginalFiniteMarkLabel 4 := by
  rw [marks,marks,actual_index,actual_index]
  exact t.1

theorem cap_reversal (t : CapOrder m) : CapOrder (m ∘ reverseShort) := by
  exact ⟨t.1.symm,t.2⟩

theorem swap_number (m : Ten → ℤ) (d : ℤ) :
    (numbers (d,m ∘ reverseShort)).x = (numbers (d,m)).x := by
  rw [first_identity,first_identity,k_formula,k_formula]
  simp only [Function.comp_apply,Equiv.sum_comp reverseShort m]
  rfl
end

section
/-! The same orientation of the two short positions works for all plane degrees. -/
open FastCurve Matrix FirstNormalNativeConductor
open EPI.Mixed.Effective EPI.Incidence.Coble.TwoWeights.Applications
open FirstNormalNativeConductor (actualOriginalFiniteMarkLabel actual_original_finite_mark_label_succ)
variable {m : Ten → ℤ} {j : Row} {d : ℤ}

theorem move_iff (m : Ten → ℤ) (d : ℤ) (σ : Fin 9 → Fin 9) :
    Moved (d,m) σ ↔
    (∏ i, nodeWeight i ^ m (σ i).succ)^2 ≠
      (∏ i, nodeWeight i ^ m (σ (flip i)).succ)^2 := by
  unfold Moved square
  rw [scalar_formula _ _ 0,scalar_formula _ _ 0,mul_pow,mul_pow,
    Ne,Ne,mul_right_inj' (pow_ne_zero _ (zpow_ne_zero _ w_ne))]
  simp only [Function.comp_apply,sub_zero]

def Oriented (m : Ten → ℤ) :=
  CapOrder m ∧ ∀ d : ℤ, Moved (d,m) actualOriginalFiniteMarkLabel

theorem orient (t : CapOrder m) : Oriented m ∨ Oriented (m ∘ reverseShort) := by
  have u := choose_orientation (D:=(0,m)) (D':=(0,m ∘ reverseShort))
    (σ:=actualOriginalFiniteMarkLabel) (σ':=actualOriginalFiniteMarkLabel) (by rw [swap_number]) (swap_marks m 0) (short_distinct t)
  exact u.imp (fun h => ⟨t,fun d => (move_iff m d _).mpr ((move_iff _ _ _).mp h)⟩)
    (fun h => ⟨cap_reversal t,fun d => (move_iff _ d _).mpr ((move_iff _ _ _).mp h)⟩)

theorem orient_perm (t : CapOrder m) :
    ∃ τ : Equiv.Perm Ten, τ 0 = 0 ∧ Oriented (m ∘ τ) := by
  rcases orient t with o|o
  · exact ⟨Equiv.refl _,rfl,o⟩
  exact ⟨reverseShort,rfl,o⟩
end

end
end EPI.Elliptic.FiniteMark
