import EPIPaperICriticalProjectiveFormsFatPointJets
import EPIPaperICriticalProjectiveGlobalSectionOverlap

/-! Exact all-degree coefficient sum for the actual homogeneous form
already used by the selected original affine jet square. The old
coefficient vector is not a model: its pinned homogenization is this
explicit form on that very Fin3 plane. -/
namespace BiranII.ActualFin3HomogeneousLowerFormula
open MvPolynomial BiranII EPI.PolynomialJet
open EPIPaperI.CriticalProjectiveFormsFatPointJets EPIPaperI.CriticalProjectiveGlobalSectionOverlap
open EPIPaperI.CriticalProjectiveX0WeightFrame
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]

def actualLowerMonomial (d : ℕ) (t : Fin (d+1)) (a : Fin (t.val+1)) :
    planeGrading k d :=
  ⟨(X 0 ^ (d-t.val) * X 1 ^ a.val) * X 2 ^ a.rev.val, by
    have hm := SetLike.mul_mem_graded
      (SetLike.mul_mem_graded (baseCoord_pow_degree k 0 (d-t.val))
        (baseCoord_pow_degree k 1 a.val)) (baseCoord_pow_degree k 2 a.rev.val)
    have hR := BiranII.rev_total a
    have ht := t.isLt
    have hD : ((d-t.val) * 1 + a.val * 1) + a.rev.val * 1 = d := by omega
    exact Eq.mp (congrArg (fun j => ((X 0 ^ (d-t.val) * X 1 ^ a.val) *
      X 2 ^ a.rev.val : MvPolynomial (Fin 3) k) ∈ planeGrading k j) hD) hm⟩

def actualLowerHomogeneousSum (d : ℕ) (c : Lower k (d+1)) : planeGrading k d :=
  ∑ t : Fin (d+1), ∑ a : Fin (t.val+1), c t a • actualLowerMonomial k d t a

theorem actual_lower_homogeneous_sum_polynomial (d : ℕ) (c : Lower k (d+1)) :
    (actualLowerHomogeneousSum k d c).val =
      ∑ t : Fin (d+1), ∑ a : Fin (t.val+1),
        C (c t a) * ((X 0 ^ (d-t.val) * X 1 ^ a.val) * X 2 ^ a.rev.val) := by
  simp only [actualLowerHomogeneousSum,Submodule.coe_sum,Submodule.coe_smul,
    MvPolynomial.smul_eq_C_mul,actualLowerMonomial]

private theorem actual_dehom_succ (i : Fin 2) :
    TauCeti.dehomogenize (R := k) (0 : Fin 3) (X i.succ) = X i := by
  rw [TauCeti.dehomogenize_X, ← Fin.succAbove_zero_apply, Fin.insertNth_apply_succAbove]

theorem actual_lower_homogeneous_sum_affine (d : ℕ) (c : Lower k (d+1)) :
    TauCeti.dehomogenize (R := k) (0 : Fin 3) (actualLowerHomogeneousSum k d c).val =
      polynomial k (d+1) c := by
  have h0 : TauCeti.dehomogenize (R := k) (0 : Fin 3) (X 0) = 1 := by
    rw [TauCeti.dehomogenize_X,Fin.insertNth_apply_same]
  have h1 : TauCeti.dehomogenize (R := k) (0 : Fin 3) (X 1) = X 0 :=
    actual_dehom_succ k 0
  have h2 : TauCeti.dehomogenize (R := k) (0 : Fin 3) (X 2) = X 1 :=
    actual_dehom_succ k 1
  have hC (r : k) : TauCeti.dehomogenize (R := k) (0 : Fin 3) (C r) = C r :=
    (TauCeti.dehomogenize (R := k) (0 : Fin 3)).commutes r
  rw [actual_lower_homogeneous_sum_polynomial,polynomial_apply]
  simp only [map_sum,map_mul,map_pow,h0,h1,h2,hC,one_pow,one_mul,mul_assoc]

theorem actual_forms_of_jet_coefficients_explicit (d : ℕ) (c : Lower k (d+1)) :
    (formsOfJetCoefficients d c).val =
      ∑ t : Fin (d+1), ∑ a : Fin (t.val+1),
        C (c t a) * ((X 0 ^ (d-t.val) * X 1 ^ a.val) * X 2 ^ a.rev.val) := by
  have he : formsOfJetCoefficients d c = actualLowerHomogeneousSum k d c := by
    apply (homogeneousChartEquiv k d).injective
    change homogeneousChartEquiv k d ((homogeneousChartEquiv k d).symm (bounded k d c)) = _
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    exact (actual_lower_homogeneous_sum_affine k d c).symm
  rw [he,actual_lower_homogeneous_sum_polynomial]

end
end BiranII.ActualFin3HomogeneousLowerFormula
