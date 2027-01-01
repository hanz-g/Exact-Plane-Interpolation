import BiranIIActualFin3HomogeneousLowerFormula
import BiranIIOriginalTauFirstPlaneLabels
import BiranIIProjectiveLabelledHyperplaneMap

/-! Actual polynomial of the attaching trace of the ambient form on
the same canonical tau-first plane and retained binary labels. This
is the algebraic half of the actual native section readback; only the
highest ordered layer survives deletion of the parameter. -/
namespace BiranII.ActualTauFirstAttachingTopForm
open MvPolynomial BiranII
open BiranII.OriginalTauFirstPlaneLabels BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.PolynomialDeletePivot BiranII.ActualFin3HomogeneousLowerFormula
open EPIPaperI.CriticalProjectiveFormsFatPointJets
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

abbrev RetainedLabels := {j : Option (Fin 2) // j ≠ none}
def retainedAxis (j : Fin 2) : RetainedLabels := ⟨some j,by simp⟩

def actualTauFirstCoefficientDelete :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial RetainedLabels k :=
  (polynomialDeletePivot (k := k) (none : Option (Fin 2))).comp
    (MvPolynomial.rename tauFirstPlaneLabelEquiv.symm)

theorem actual_tau_first_coefficient_delete_parameter :
    actualTauFirstCoefficientDelete k (X (0 : Fin 3)) = 0 := by
  change polynomialDeletePivot (k := k) (none : Option (Fin 2))
    (MvPolynomial.rename tauFirstPlaneLabelEquiv.symm (X (0 : Fin 3))) = 0
  rw [MvPolynomial.rename_X,← tau_first_plane_parameter,Equiv.symm_apply_apply]
  exact projective_labelled_hyperplane_X_zero (k := k) (none : Option (Fin 2))

theorem actual_tau_first_coefficient_delete_axis (i : Fin 2) :
    actualTauFirstCoefficientDelete k (X i.succ) = X (retainedAxis i) := by
  change polynomialDeletePivot (k := k) (none : Option (Fin 2))
    (MvPolynomial.rename tauFirstPlaneLabelEquiv.symm (X i.succ)) = X (retainedAxis i)
  rw [MvPolynomial.rename_X,← tau_first_plane_axis,Equiv.symm_apply_apply]
  exact polynomialDeletePivot_X (none : Option (Fin 2)) (retainedAxis i)

theorem actual_tau_first_attaching_top_form (d : ℕ) (c : Lower k (d+1)) :
    actualTauFirstCoefficientDelete k (formsOfJetCoefficients d c).val =
      ∑ a : Fin (d+1),
        C (c (Fin.last d) a) * (X (retainedAxis 0) ^ a.val * X (retainedAxis 1) ^ a.rev.val) := by
  let g := actualTauFirstCoefficientDelete k
  have h0 : g (X (0 : Fin 3)) = 0 := actual_tau_first_coefficient_delete_parameter k
  have h1 : g (X (1 : Fin 3)) = X (retainedAxis 0) :=
    actual_tau_first_coefficient_delete_axis k 0
  have h2 : g (X (2 : Fin 3)) = X (retainedAxis 1) :=
    actual_tau_first_coefficient_delete_axis k 1
  have hC (r : k) : g (C r) = C r := g.commutes r
  change g (formsOfJetCoefficients d c).val = _
  rw [actual_forms_of_jet_coefficients_explicit k d c]
  simp only [map_sum,map_mul,map_pow,h0,h1,h2,hC]
  rw [Finset.sum_eq_single (Fin.last d)]
  · simp only [Fin.val_last,Nat.sub_self,pow_zero,one_mul]
  · intro t _ ht
    have hlt : t.val < d := by
      have he : t.val ≠ d := fun h => ht (Fin.ext h)
      have hle := t.isLt
      omega
    have hne : d-t.val ≠ 0 := by omega
    apply Finset.sum_eq_zero
    intro j _
    rw [zero_pow hne,zero_mul,zero_mul,mul_zero]
  · simp

end
end BiranII.ActualTauFirstAttachingTopForm
