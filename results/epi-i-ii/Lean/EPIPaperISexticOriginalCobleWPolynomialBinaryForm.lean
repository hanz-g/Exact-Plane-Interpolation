import EPICobleBivariatePolynomialCoefficientTable
import EPICobleHomogeneousBinaryCoefficientBasis
import EPIPaperISexticOriginalCobleOppositeRatFuncCompletion
import EPIPaperICobleWBranchSeries

/-! The literal polynomial read from the original W chart determines
the degree-h binary form over K(z), with coefficients in K[z].
This construction preserves the actual coefficient table and degree
bound, rather than assuming a binary form representing the section. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.CobleBivariatePolynomialCoefficientTable
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
private def binaryArrayForm {L : Type u} [Field L] (h : ℕ) (c : Fin (h+1) → L) :
    BinaryForm L h := by
  refine ⟨(∑ j : Fin (h+1), MvPolynomial.monomial (binaryCoeffExponent h j) (c j) :
      MvPolynomial (Fin 2) L),?_⟩
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  apply MvPolynomial.isHomogeneous_monomial
  unfold binaryCoeffExponent
  rw [map_add,Finsupp.degree_single,Finsupp.degree_single]
  have hi : j.val ≤ h := Nat.lt_succ_iff.mp j.isLt
  omega

private theorem binaryArrayForm_coeff {L : Type u} [Field L] (h : ℕ)
    (c : Fin (h+1) → L) (j : Fin (h+1)) :
    (binaryArrayForm h c).val.coeff (binaryCoeffExponent h j) = c j :=
  binaryMonomialArray_coeff h c j

variable (K : Type u) [Field K]
private abbrev into := algebraMap (Polynomial K) (RatFunc K)

def originalCobleWPolynomialBinaryForm (P : WChartRing K) (h q : ℕ) :
    BinaryForm (RatFunc K) h :=
  binaryArrayForm h (fun j => into K (bivariateBaseCoefficient K P q (h-j.val)))

theorem original_Coble_W_binary_form_exact_base_coefficients
    (P : WChartRing K) (h q : ℕ) (j : Fin (h+1)) :
    (originalCobleWPolynomialBinaryForm K P h q).val.coeff (binaryCoeffExponent h j) =
      into K (bivariateBaseCoefficient K P q (h-j.val)) :=
  binaryArrayForm_coeff h (fun k => into K (bivariateBaseCoefficient K P q (h-k.val))) j

theorem original_Coble_W_binary_form_base_coefficient_degree
    (P : WChartRing K) (h q : ℕ) :
    ∃ a : Fin (h+1) → K[X],
      (∀ j, (originalCobleWPolynomialBinaryForm K P h q).val.coeff (binaryCoeffExponent h j) = into K (a j)) ∧
      (∀ j, (a j).natDegree ≤ q) :=
  ⟨fun j => bivariateBaseCoefficient K P q (h-j.val),
    original_Coble_W_binary_form_exact_base_coefficients K P h q,
    fun j => bivariate_base_coefficient_degree_le K P q (h-j.val)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
