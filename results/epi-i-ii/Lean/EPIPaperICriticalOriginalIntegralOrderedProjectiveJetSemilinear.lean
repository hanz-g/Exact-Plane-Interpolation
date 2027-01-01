import EPIPaperICriticalActualGenericProjectiveJetsToSecondSection

/-! The integral projective jet condition is the actual kernel of an
e-semilinear map, over the original DVR, not merely a predicate on forms.
The coefficient column and marking order are the existing original ones. -/
namespace EPIPaperI.CriticalOriginalIntegralOrderedProjectiveJetSemilinear
open AlgebraicGeometry MvPolynomial
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIPaperI.CriticalActualGenericProjectiveJetsToSecondSection

set_option autoImplicit false
noncomputable section
universe u
variable {k K : Type u} [Field k] [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem originalGenericHomogeneousForm_add (e : Base k →+* K) {D : ℕ}
    (F G : planeGrading (Base k) D) :
    originalGenericHomogeneousForm e (F + G) =
      originalGenericHomogeneousForm e F + originalGenericHomogeneousForm e G := by
  apply Subtype.ext
  exact map_add (MvPolynomial.map e) F.val G.val

private theorem originalGenericHomogeneousForm_smul (e : Base k →+* K) {D : ℕ}
    (r : Base k) (F : planeGrading (Base k) D) :
    originalGenericHomogeneousForm e (r • F) = e r • originalGenericHomogeneousForm e F := by
  apply Subtype.ext
  change MvPolynomial.map e (r • F.val) = e r • MvPolynomial.map e F.val
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul]

def originalIntegralOrderedProjectiveJet (e : Base k →+* K) (p : Marks k)
    (n : Fin 10 → ℕ) (D : ℕ) : planeGrading (Base k) D →ₛₗ[e] BiranII.Targets K n where
  toFun H :=
    BiranII.atSites n (fun i => (e (p i).1, e (p i).2)) (D + 1)
      (originalGenericProjectiveJetCoefficients e H)
  map_add' F G := by
    unfold originalGenericProjectiveJetCoefficients
    rw [originalGenericHomogeneousForm_add, map_add, map_add]
  map_smul' r F := by
    unfold originalGenericProjectiveJetCoefficients
    rw [originalGenericHomogeneousForm_smul, map_smul, map_smul]

theorem originalIntegralOrderedProjectiveJet_ker (e : Base k →+* K) (p : Marks k)
    (n : Fin 10 → ℕ) (D : ℕ) (H : planeGrading (Base k) D) :
    H ∈ (originalIntegralOrderedProjectiveJet e p n D).ker ↔
      BiranII.atSites n (fun i => (e (p i).1, e (p i).2)) (D + 1)
        (originalGenericProjectiveJetCoefficients e H) = 0 :=
  LinearMap.mem_ker

end
end EPIPaperI.CriticalOriginalIntegralOrderedProjectiveJetSemilinear
