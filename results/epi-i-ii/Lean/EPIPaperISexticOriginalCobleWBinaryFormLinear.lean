import EPIPaperISexticOriginalCobleWPolynomialBinaryForm
import EPICobleBivariateCoefficientTransposeLinear

/-! The exact original binary form over K(z) is additive and
respects the scalar action of the SAME K under algebraMap.
The reciprocal transform is already linear over K(z), so this
allows a canonical K-linear restriction to the original polynomial
constraint space once inverse-polynomial existence is established. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.CobleBivariatePolynomialCoefficientTable
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]
private abbrev T := RatFunc K
private abbrev F (h q : ℕ) (p : WChartRing K) := originalCobleWPolynomialBinaryForm K p h q

private theorem binaryForm_eq_of_all_original_coeffs (h : ℕ)
    (f g : BinaryForm (T K) h)
    (he : ∀ j : Fin (h+1), f.val.coeff (binaryCoeffExponent h j) =
      g.val.coeff (binaryCoeffExponent h j)) : f=g := by
  apply Subtype.ext
  exact (binaryForm_eq_sum_its_monomials h f).trans
    ((Finset.sum_congr rfl (fun j _ => congrArg (MvPolynomial.monomial (binaryCoeffExponent h j)) (he j))).trans
      (binaryForm_eq_sum_its_monomials h g).symm)

theorem original_Coble_W_binary_form_add (h q : ℕ) (p r : WChartRing K) :
    F K h q (p+r) = F K h q p + F K h q r := by
  apply binaryForm_eq_of_all_original_coeffs K h
  intro j
  change (F K h q (p+r)).val.coeff (binaryCoeffExponent h j) =
    ((F K h q p).val + (F K h q r).val).coeff (binaryCoeffExponent h j)
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,original_Coble_W_binary_form_exact_base_coefficients,
    original_Coble_W_binary_form_exact_base_coefficients,
    original_Coble_W_binary_form_exact_base_coefficients]
  exact (congrArg (algebraMap (Polynomial K) (T K))
    ((bivariateBaseCoefficientLinear K q (h-j.val)).map_add p r)).trans (map_add _ _ _)

theorem original_Coble_W_binary_form_smul_from_K (h q : ℕ) (c : K) (p : WChartRing K) :
    F K h q (c • p) = (algebraMap K (T K) c) • F K h q p := by
  apply binaryForm_eq_of_all_original_coeffs K h
  intro j
  change (F K h q (c • p)).val.coeff (binaryCoeffExponent h j) =
    ((algebraMap K (T K) c) • (F K h q p).val).coeff (binaryCoeffExponent h j)
  rw [AddMonoidAlgebra.coeff_smul_apply,original_Coble_W_binary_form_exact_base_coefficients,
    original_Coble_W_binary_form_exact_base_coefficients]
  have hLin := (bivariateBaseCoefficientLinear K q (h-j.val)).map_smul c p
  change bivariateBaseCoefficient K (c • p) q (h-j.val) =
    c • bivariateBaseCoefficient K p q (h-j.val) at hLin
  rw [hLin,Algebra.smul_def,map_mul,smul_eq_mul,
    ← IsScalarTower.algebraMap_apply K (Polynomial K) (T K)]

end EPIPaperISexticProj.E0AlgebraicSpecialization
