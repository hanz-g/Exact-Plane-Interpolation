import EPIPaperISexticOriginalCobleOppositeRectangleMatrix
import EPIPaperISexticOriginalCobleOppositeRectanglePairMonomial

/-! Paper I, Section 13: the ordinary rectangle matrix itself has exactly the manuscript
monomial entries. The coefficient-box inverse on a single standard column is the original X^i
z^j. This connects the actual matrix (not a model of its linear map) to the already checked
weighted-jet and pair-J formulas. No numerical rank is evaluated. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial Matrix
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_rectangle_monomial_mem_box (h p : ℕ) (a : Grid h p) :
    originalCobleRectangleMonomial K a.1.val a.2.val ∈ coefficientBox K h p := by
  rw [mem_coefficientBox_iff]
  intro i j ho
  have ha₁ := a.1.isLt
  have ha₂ := a.2.isLt
  by_cases hj : j=a.2.val
  · have hi : i≠a.1.val := by omega
    rw [originalCobleRectangleMonomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      ite_eq_left hj,mul_one,Polynomial.coeff_X_pow,ite_eq_right hi]
  · rw [originalCobleRectangleMonomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      ite_eq_right hj,mul_zero,Polynomial.coeff_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_rectangle_basis_readback (h p : ℕ) (a : Grid h p) :
    ((coefficientBoxLinearEquiv K h p).symm (Pi.single a (1:K))).val =
      originalCobleRectangleMonomial K a.1.val a.2.val := by
  classical
  let E := coefficientBoxLinearEquiv K h p
  let M : coefficientBox K h p :=
    ⟨originalCobleRectangleMonomial K a.1.val a.2.val,
      original_Coble_rectangle_monomial_mem_box K h p a⟩
  have hM : E M = Pi.single a (1:K) := by
    funext b
    change coefficientBoxLinearEquiv K h p M b = (Pi.single a (1:K) : Grid h p → K) b
    rw [coefficientBoxLinearEquiv_apply]
    change ((originalCobleRectangleMonomial K a.1.val a.2.val).coeff b.2.val).coeff b.1.val = _
    by_cases hj : b.2.val=a.2.val
    · by_cases hi : b.1.val=a.1.val
      · have hb : b=a := Prod.ext (Fin.ext hi) (Fin.ext hj)
        subst b
        rw [originalCobleRectangleMonomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
          ite_eq_left rfl,mul_one,Polynomial.coeff_X_pow,ite_eq_left rfl,Pi.single_eq_same]
      · have hb : b≠a := fun he => hi (congrArg (fun c : Grid h p => c.1.val) he)
        rw [originalCobleRectangleMonomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
          ite_eq_left hj,mul_one,Polynomial.coeff_X_pow,ite_eq_right hi,Pi.single_eq_of_ne hb]
    · have hb : b≠a := fun he => hj (congrArg (fun c : Grid h p => c.2.val) he)
      rw [originalCobleRectangleMonomial,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
        ite_eq_right hj,mul_zero,Polynomial.coeff_zero,Pi.single_eq_of_ne hb]
  have he : E.symm (Pi.single a (1:K)) = M := by
    apply E.injective
    rw [E.apply_symm_apply,hM]
  exact congrArg (fun z : coefficientBox K h p => z.val) he

theorem original_Coble_rectangle_matrix_entry_monomial (h p t w : ℕ) (u₀ : ℤ)
    (r : OriginalCobleRectangleRowIndex h p t u₀.toNat) (a : Grid h p) :
    originalCobleRectangleConstraintMatrix K h p t w u₀ r a =
      originalCobleRectangleRowsLinear K h p t w u₀
        (originalCobleRectangleMonomial K a.1.val a.2.val) r := by
  classical
  rw [originalCobleRectangleConstraintMatrix,LinearMap.toMatrix'_apply]
  change originalCobleRectangleRowsLinear K h p t w u₀
    ((coefficientBoxLinearEquiv K h p).symm (Pi.single a (1:K))).val r = _
  rw [original_Coble_rectangle_basis_readback K h p a]

theorem original_Coble_rectangle_matrix_weight_entry (h p t w : ℕ) (u₀ : ℤ)
    (a : Grid h p) (r : OriginalCobleRectangleWeightIndex p u₀.toNat) :
    originalCobleRectangleConstraintMatrix K h p t w u₀ (Sum.inl r) a =
      (a.2.val.choose r.2.1.val : K)*
        ((a.1.val+2*(a.2.val-r.2.1.val)).choose r.2.2.val : K)*
        (-originalCobleEulerAllBranchParameter K r.1)^
          (a.1.val+2*(a.2.val-r.2.1.val)-r.2.2.val) := by
  rw [original_Coble_rectangle_matrix_entry_monomial]
  change originalCobleRectangleWeightRowsLinear K p u₀.toNat
    (originalCobleRectangleMonomial K a.1.val a.2.val) r = _
  exact original_Coble_rectangle_monomial_weight_entry K h p u₀.toNat a r

theorem original_Coble_rectangle_matrix_pair_entry (h p t w : ℕ) (u₀ : ℤ)
    (a : Grid h p) (r : OriginalCobleManuscriptPairRowIndex h t) :
    originalCobleRectangleConstraintMatrix K h p t w u₀ (Sum.inr r) a =
      (originalCobleOppositeManuscriptJPolynomial K (false,r.1)
        (originalCobleRectangleMonomial K a.1.val a.2.val) h p w u₀).coeff r.2.val -
      (originalCobleOppositeManuscriptJPolynomial K (true,r.1)
        (originalCobleRectangleMonomial K a.1.val a.2.val) h p w u₀).coeff r.2.val := by
  rw [original_Coble_rectangle_matrix_entry_monomial]
  change originalCobleOppositeManuscriptPairRowsLinear K h p t w u₀
    (originalCobleRectangleMonomial K a.1.val a.2.val) r = _
  exact original_Coble_manuscript_pair_rows_linear_readback K h p t w u₀ _ r

end EPIPaperISexticProj.E0AlgebraicSpecialization
