import EPIPaperISexticOriginalCobleOppositeSignedInverseGraph
import EPIPaperISexticOriginalCobleOppositeClearedBranchEvaluation
import EPIPaperISexticOriginalCobleOppositeMatchingLeading

/-! The same original inverse polynomial and graph rows supply all twenty leading matching
polynomials (13.3). This is the algebraic leading identity with Φ₀(a)=a², not the geometric
equality between the two branches at each old E_i. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open Polynomial EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := originalCobleEulerAllBranchParameter K i
private abbrev PNeg := (originalCobleEulerAllBranchPolynomial K).comp (-Polynomial.X)

theorem original_Coble_signed_inverse_graph_and_every_matching_leading
    (F : WChartRing K) (h q p t w : ℕ) (u₀ : ℤ)
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=q+20*h)
    (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (hF : F.natDegree ≤ q) (hCoe : ∀ k, (F.coeff k).natDegree ≤ h)
    (hOld : ∀ i : ActualE0BranchIndex, (branchParameter K)^t ∣ branchSeriesMap K (a K i) F) :
    ∃ (G : WChartRing K) (U : Fin (p+1) → K[X]),
      G.natDegree ≤ p ∧ (∀ k, (G.coeff k).natDegree ≤ h) ∧
      originalCobleWPolynomialBinaryForm K G h p =
        (originalCobleOppositeFractionTransform K h u₀).symm (originalCobleWPolynomialBinaryForm K F h q) ∧
      (∀ i : ActualE0BranchIndex, (branchParameter K)^u₀.toNat ∣ branchSeriesMap K (-a K i) G) ∧
      (∀ j, (U j).natDegree ≤ min (6*w+38*j.val) (h+2*(p-j.val))) ∧
      G = ∑ j : Fin (p+1), Polynomial.C ((PNeg K)^((u₀-2*(j.val : ℤ)).toNat)*U j)*
        (Z K-(Y K)^2)^j.val ∧
      ∀ i : ActualE0BranchIndex,
        PowerSeries.coeff t (branchSeriesMap K (a K i) F) =
          Polynomial.C (((originalCobleEulerAllBranchPolynomial K).derivative.eval (a K i))^t*((a K i)^2)^w)*
            originalCobleOppositeMatchingJ K i G h p u₀ w ((a K i)^2) ∧
        (originalCobleOppositeMatchingJ K i G h p u₀ w ((a K i)^2)).natDegree ≤ min h (t/2) := by
  obtain ⟨G,U,hG,hGdeg,hForm,hOpp,_,hDeg,hSum⟩ :=
    original_Coble_signed_inverse_opposite_graph_expansion K F h q p t w u₀ ht hN hNum hF hCoe hOld
  have hTransform : originalCobleOppositeFractionTransform K h u₀
      (originalCobleWPolynomialBinaryForm K G h p) = originalCobleWPolynomialBinaryForm K F h q := by
    rw [hForm,LinearEquiv.apply_symm_apply]
  refine ⟨G,U,hG,hGdeg,hForm,hOpp,hDeg,hSum,?_⟩
  intro i
  have ha : a K i ≠ 0 := EPI.Roster.model.branch_nonzero
    (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  have hClr := original_Coble_actual_13_5_cleared_branch_identity_signed K i F G h q p u₀ hF hCoe hTransform
  exact original_Coble_opposite_matching_J_actual_leading_signed K i F G h q p t u₀ w (by omega)
    ((a K i)^2) (pow_ne_zero 2 ha) hF (hOld i) hClr

end EPIPaperISexticProj.E0AlgebraicSpecialization
