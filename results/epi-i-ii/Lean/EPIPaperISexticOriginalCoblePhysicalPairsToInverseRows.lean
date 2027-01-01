import EPIPaperISexticOriginalCoblePhysicalPairToManuscriptJRow
import EPIPaperISexticOriginalCobleOppositeActualWeightedSpaceLinear
import EPIPaperISexticOriginalCobleOppositeManuscriptPairRowsLinear

/-! Exact end of the physical-pair proof: use the already-linear,
unique (13.5) inverse of this actual old weighted polynomial,
and the same physical calibration on all original ten pairs.
This converts the actual paired values into the literal matrix
row vanishing premise, not an alternative polynomial choice. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0PairIndex) (b : Bool) := originalCobleEulerAllBranchParameter K (b,i)
private abbrev P := originalCobleEulerAllBranchPolynomial K
private abbrev H (i : ActualE0PairIndex) (b : Bool) := paramPolynomial (RingHom.id K) (a K i b) (formA K)
private abbrev R (i : ActualE0PairIndex) := originalCobleCubicOtherBranchProduct K i

theorem original_Coble_physical_pairs_zero_on_actual_inverse_rows
    (d h q p t varpi : ℕ) (u₀ : ℤ)
    (hd : d=6*q+varpi) (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=q+20*h)
    (f : OriginalCobleOldWeightedPolynomialSpace K h q t)
    (ell : K) (κ : ActualE0PairIndex→K) (hκ : ∀ i, κ i≠0)
    (hPhysical : ∀ (i : ActualE0PairIndex) (k : ℕ), k≤min h (t/2) →
      ∃ c : K, ∃ raw : Bool→K,
      (∀ b, (PowerSeries.coeff t (branchSeriesMap K (a K i b) f.val)).coeff k =
        (ell*(H K i b)^d)*raw b*((P K).derivative.eval (a K i b))^(t-2*k)) ∧
      (∀ b, c=ell*((H K i b)^6)^q*
        ((((H K i b)^6)*(κ i*(R K i).eval (a K i b)/(H K i b)^3)^2)⁻¹)^k*raw b)) :
    originalCobleOppositeManuscriptPairRowsLinear K h p t varpi u₀
      (originalCobleActualInverseWeightedSpaceLinear K h q p t u₀ ht hN f).val=0 := by
  let I := originalCobleActualInverseWeightedSpaceLinear K h q p t u₀ ht hN
  let G : WChartRing K := (I f).val
  let T := originalCobleOppositeFractionTransform K h u₀
  have hRead : originalCobleWPolynomialBinaryForm K G h p =
      T.symm (originalCobleWPolynomialBinaryForm K f.val h q) :=
    original_Coble_actual_opposite_inverse_polynomial_linear_readback K h q p t u₀
      (original_Coble_actual_inverse_lands_in_opposite_constraint_space K h q p t u₀ ht hN) f
  have hForm : T (originalCobleWPolynomialBinaryForm K G h p)=originalCobleWPolynomialBinaryForm K f.val h q :=
    (congrArg T hRead).trans (T.apply_symm_apply _)
  obtain ⟨hFq,hFh⟩ := (mem_coefficientBox_iff_degree_bounds K h q f.val).mp f.property.1
  apply original_Coble_manuscript_pair_rows_zero_of_equal K h p t varpi u₀ G
  intro i k hk
  obtain ⟨c,raw,hTop,hCal⟩ := hPhysical i k hk
  have hk' : 2*k≤t := by omega
  have ht' : (t : ℤ)+u₀=2*(h : ℤ) := by omega
  exact original_Coble_physical_pair_top_to_manuscript_J_row K i f.val G d q h p t varpi k u₀
    (κ i) c ell raw (hκ i) hd hk' ht' hFq hFh (fun b => f.property.2 (b,i)) hForm hTop hCal
end EPIPaperISexticProj.E0AlgebraicSpecialization
