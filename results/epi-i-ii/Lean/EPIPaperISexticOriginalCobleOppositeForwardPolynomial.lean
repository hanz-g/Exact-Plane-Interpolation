import EPIPaperISexticOriginalCobleOppositeAdjugatePolynomialNumerator
import EPIPaperISexticOriginalCobleWPolynomialBinaryForm

/-! The actual W polynomial, transposed to the base-coefficient
convention K[z][y], and the forward actual ruling substitution.
Both are read from the same homogeneous coefficient table. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperI.CobleWBranchSeries EPI.CobleOppositeRuling
open EPI.CobleBivariatePolynomialCoefficientTable
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev L := RatFunc K
private abbrev into := algebraMap (Polynomial K) (L K)
private abbrev A := originalCobleOppositeEven K
private abbrev B := originalCobleOppositeOdd K
private abbrev E := originalOppositeBinaryDehom K
private abbrev H (F : WChartRing K) (h q : ℕ) := originalCobleWPolynomialBinaryForm K F h q

def originalCobleWTransposedPolynomial (F : WChartRing K) (h q : ℕ) : (K[X])[X] :=
  ∑ j : Fin (h+1), Polynomial.C (bivariateBaseCoefficient K F q (h-j.val))*Polynomial.X^(h-j.val)

def originalCobleOppositeForwardS0 : (K[X])[X] :=
  Polynomial.C (A K)+Polynomial.C (B K)*Polynomial.X

def originalCobleOppositeForwardS1 : (K[X])[X] :=
  Polynomial.C (Polynomial.X*B K)+Polynomial.C (A K)*Polynomial.X

def originalCobleOppositeForwardNumerator (G : WChartRing K) (h p : ℕ) : (K[X])[X] :=
  ∑ j : Fin (h+1), Polynomial.C (bivariateBaseCoefficient K G p (h-j.val)) *
    (originalCobleOppositeForwardS0 K)^j.val*(originalCobleOppositeForwardS1 K)^(h-j.val)

omit [CharZero K] [IsAlgClosed K] in
theorem original_Coble_W_transposed_polynomial_dehom (F : WChartRing K) (h q : ℕ) :
    Polynomial.map (into K) (originalCobleWTransposedPolynomial K F h q) =
      E K (H K F h q).val := by
  have eX₀ : E K (MvPolynomial.X 0) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
  have eX₁ : E K (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ _
  have eC (r : L K) : E K (MvPolynomial.C r) = Polynomial.C r := MvPolynomial.eval₂Hom_C _ _ _
  rw [binaryForm_eq_sum_its_monomials h (H K F h q),map_sum]
  unfold originalCobleWTransposedPolynomial
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [binary_monomial_eq_two_powers,original_Coble_W_binary_form_exact_base_coefficients]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
    map_mul,map_pow,eC,eX₀,eX₁,one_pow,mul_one]

theorem original_Coble_W_forward_polynomial_dehom (G : WChartRing K) (h p : ℕ) :
    Polynomial.map (into K) (originalCobleOppositeForwardNumerator K G h p) =
      E K (rulingChange (originalCobleOppositeEvenFraction K) (originalCobleOppositeOddFraction K)
        (originalCobleOppositeZ K*originalCobleOppositeOddFraction K)
        (originalCobleOppositeEvenFraction K) (H K G h p).val) := by
  let c := originalCobleOppositeEvenFraction K
  let b := originalCobleOppositeOddFraction K
  let z := originalCobleOppositeZ K
  let T := rulingChange c b (z*b) c
  have hX₀ : T (MvPolynomial.X 0) = MvPolynomial.C c*MvPolynomial.X 0+MvPolynomial.C b*MvPolynomial.X 1 :=
    MvPolynomial.aeval_X _ _
  have hX₁ : T (MvPolynomial.X 1) = MvPolynomial.C (z*b)*MvPolynomial.X 0+MvPolynomial.C c*MvPolynomial.X 1 :=
    MvPolynomial.aeval_X _ _
  have eX₀ : E K (MvPolynomial.X 0) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
  have eX₁ : E K (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ _
  have eC (r : L K) : E K (MvPolynomial.C r) = Polynomial.C r := MvPolynomial.eval₂Hom_C _ _ _
  have hC (r : L K) : T (MvPolynomial.C r) = MvPolynomial.C r := T.commutes r
  change _ = E K (T (H K G h p).val)
  rw [binaryForm_eq_sum_its_monomials h (H K G h p),map_sum,map_sum]
  unfold originalCobleOppositeForwardNumerator originalCobleOppositeForwardS0 originalCobleOppositeForwardS1
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [binary_monomial_eq_two_powers,original_Coble_W_binary_form_exact_base_coefficients]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,
    map_mul,map_pow,map_add,hC,hX₀,hX₁,eC,eX₀,eX₁,mul_one,c,b,z]

end EPIPaperISexticProj.E0AlgebraicSpecialization
