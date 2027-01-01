import EPIPaperISexticOriginalCobleOppositeActualInverseGraphExpansion
import EPIPaperISexticOriginalCobleOppositeClearedBranchEvaluation
import EPIPaperISexticOriginalCobleOppositeMatchingLeading

/-! The SAME original inverse polynomial supplied by (13.5) gives
the graph rows and the leading polynomial J at all original twenty
branches. The nonzero normalization values φ are explicit until
their geometric cubic/old-fibre frame comparison is supplied. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev PNeg := (P K).comp (-Polynomial.X)
private abbrev R (h : ℕ) (u₀ : ℤ) := originalCobleOppositeFractionTransform K h u₀

theorem original_Coble_actual_inverse_graph_and_matching_leading_polynomials
    (F : WChartRing K) (h q p t u₀ varpi : ℕ)
    (ht : t+u₀=2*h) (hN : p+20*t=q+20*h) (hNum : h+2*p=6*varpi+20*u₀)
    (hF : F.natDegree ≤ q) (hCoe : ∀ k, (F.coeff k).natDegree ≤ h)
    (hOld : ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣ branchSeriesMap K (a K i) F)
    (φ : ActualE0BranchIndex → K) (hφ : ∀ i, φ i ≠ 0) :
    ∃ (G : WChartRing K) (U : Fin (p+1) → K[X]),
      originalCobleWPolynomialBinaryForm K G h p =
        (R K h (u₀ : ℤ)).symm (originalCobleWPolynomialBinaryForm K F h q) ∧
      (∀ j, (U j).natDegree ≤ min (6*varpi+38*j.val) (h+2*(p-j.val))) ∧
      G = (∑ j : Fin (p+1), Polynomial.C ((PNeg K)^(u₀-2*j.val)*U j)*(Z K-(Y K)^2)^j.val) ∧
      ∀ i : ActualE0BranchIndex,
        PowerSeries.coeff t (branchSeriesMap K (a K i) F) =
          Polynomial.C (((P K).derivative.eval (a K i))^t*(φ i)^varpi)*
            originalCobleOppositeMatchingJ K i G h p u₀ varpi (φ i) ∧
        (originalCobleOppositeMatchingJ K i G h p u₀ varpi (φ i)).natDegree ≤ min h (t/2) := by
  have ht' : (t : ℤ)=2*(h : ℤ)-(u₀ : ℤ) := by omega
  obtain ⟨G,U,hG,hGdeg,hForm,hOpp,hRows,hDegree,hSum⟩ :=
    original_Coble_inverse_opposite_graph_expansion_of_actual_old_weights
      K F h q p t u₀ varpi ht' hN hNum hF hCoe hOld
  have hTransform : R K h (u₀ : ℤ) (originalCobleWPolynomialBinaryForm K G h p) =
      originalCobleWPolynomialBinaryForm K F h q := by
    rw [hForm,LinearEquiv.apply_symm_apply]
  refine ⟨G,U,hForm,hDegree,hSum,?_⟩
  intro i
  have hClr := original_Coble_actual_13_5_cleared_branch_identity_signed
    K i F G h q p u₀ hF hCoe hTransform
  exact original_Coble_opposite_matching_J_actual_leading_signed K i F G h q p t u₀ varpi
    (by omega) (φ i) (hφ i) hF (hOld i) hClr

end EPIPaperISexticProj.E0AlgebraicSpecialization
