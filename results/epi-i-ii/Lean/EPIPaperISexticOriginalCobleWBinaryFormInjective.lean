import EPIPaperISexticOriginalCobleWPolynomialBinaryForm
import EPICobleBivariateCoefficientTransposeLinear

/-! A genuine bivariate polynomial with the specified rectangular
support is uniquely determined by its original binary form over
K(z). No new point or form is chosen. This supplies the uniqueness
part for a K-linear inverse-polynomial rank transfer. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.ProductTwistCoefficientBox EPI.CobleBivariatePolynomialCoefficientTable
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

theorem original_Coble_W_binary_form_injective_on_coefficientBox (h q : ℕ) :
    Function.Injective (fun p : coefficientBox K h q => originalCobleWPolynomialBinaryForm K p.val h q) := by
  intro p r hp
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  by_cases hk : k ≤ q
  · by_cases hj : j ≤ h
    · let i : Fin (h+1) := ⟨h-j,by omega⟩
      have hi : h-i.val=j := by dsimp [i]; omega
      have he := congrArg (fun f : BinaryForm (RatFunc K) h => f.val.coeff (binaryCoeffExponent h i)) hp
      rw [original_Coble_W_binary_form_exact_base_coefficients,
        original_Coble_W_binary_form_exact_base_coefficients,hi] at he
      have hBase := (RatFunc.algebraMap_injective K) he
      have hRead := congrArg (fun f : K[X] => f.coeff k) hBase
      rw [bivariate_base_coefficient_read K p.val q j k hk,
        bivariate_base_coefficient_read K r.val q j k hk] at hRead
      exact hRead
    · exact ((mem_coefficientBox_iff K p.val).mp p.property j k (Or.inl (by omega))).trans
        (((mem_coefficientBox_iff K r.val).mp r.property j k (Or.inl (by omega))).symm)
  · exact ((mem_coefficientBox_iff K p.val).mp p.property j k (Or.inr (by omega))).trans
      (((mem_coefficientBox_iff K r.val).mp r.property j k (Or.inr (by omega))).symm)

end EPIPaperISexticProj.E0AlgebraicSpecialization
