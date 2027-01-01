import EPIPaperISexticOriginalCobleOppositeInverseDenominator
import EPIPaperISexticOriginalCobleOppositePolynomialDegree
import EPICobleHomogeneousBinaryCoefficientBasis
import EPICobleBivariateCoefficientDegreeAlgebra

/-! Literal inverse (13.5) numerator over K[z]. Dehomogenize the
same degree-h binary form with X₀=1 and X₁=y, and use the true
adjugate entries A,−B,−zB,A to obtain the uniform denominator
P₂^t and base coefficient degree q+20h. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling EPI.CobleBivariateCoefficientDegreeAlgebra
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev into := algebraMap (Polynomial K) (RatFunc K)
private abbrev A := originalCobleOppositeEven K
private abbrev B := originalCobleOppositeOdd K
private abbrev L := RatFunc K

def originalOppositeBinaryDehom : MvPolynomial (Fin 2) (L K) →+* Polynomial (L K) :=
  MvPolynomial.eval₂Hom Polynomial.C (Fin.cases 1 (fun _ => Polynomial.X))

def originalOppositeAdjugateNumerator (h : ℕ) (a : Fin (h+1) → K[X]) : (K[X])[X] :=
  ∑ j : Fin (h+1), Polynomial.C (a j) *
    (Polynomial.C (A K)+Polynomial.C (-B K)*Polynomial.X)^j.val *
    (Polynomial.C (-(Polynomial.X*B K))+Polynomial.C (A K)*Polynomial.X)^(h-j.val)

theorem original_opposite_adjugate_numerator_degree (h q : ℕ) (a : Fin (h+1) → K[X])
    (ha : ∀ j, (a j).natDegree ≤ q) :
    CoeffDegreeLE (originalOppositeAdjugateNumerator K h a) (q+20*h) := by
  have hA := original_Coble_opposite_even_degree_le K
  have hB : (-B K).natDegree ≤ 20 := by
    rw [Polynomial.natDegree_neg]
    exact (original_Coble_opposite_odd_degree_le K).trans (by decide)
  have hZB : (-(Polynomial.X*B K)).natDegree ≤ 20 := by
    rw [Polynomial.natDegree_neg]
    exact original_Coble_opposite_z_odd_degree_le K
  exact coeff_degree_bounded_ruling_rows h q 20 a ha (A K) (-B K)
    (-(Polynomial.X*B K)) (A K) hA hB hZB hA

theorem original_opposite_adjugate_numerator_is_literal_dehom (h : ℕ)
    (F : BinaryForm (L K) h) (a : Fin (h+1) → K[X])
    (ha : ∀ j, F.val.coeff (binaryCoeffExponent h j) = into K (a j)) :
    Polynomial.map (into K) (originalOppositeAdjugateNumerator K h a) =
      originalOppositeBinaryDehom K
        (rulingChange (originalCobleOppositeEvenFraction K) (-originalCobleOppositeOddFraction K)
          (-(originalCobleOppositeZ K*originalCobleOppositeOddFraction K))
          (originalCobleOppositeEvenFraction K) F.val) := by
  let c := originalCobleOppositeEvenFraction K
  let b := originalCobleOppositeOddFraction K
  let z := originalCobleOppositeZ K
  let H := rulingChange c (-b) (-(z*b)) c
  let E := originalOppositeBinaryDehom K
  have hX₀ : H (MvPolynomial.X 0) = MvPolynomial.C c*MvPolynomial.X 0+MvPolynomial.C (-b)*MvPolynomial.X 1 :=
    MvPolynomial.aeval_X _ _
  have hX₁ : H (MvPolynomial.X 1) = MvPolynomial.C (-(z*b))*MvPolynomial.X 0+MvPolynomial.C c*MvPolynomial.X 1 :=
    MvPolynomial.aeval_X _ _
  have eX₀ : E (MvPolynomial.X 0) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
  have eX₁ : E (MvPolynomial.X 1) = Polynomial.X := MvPolynomial.eval₂Hom_X' _ _ _
  have eC (r : L K) : E (MvPolynomial.C r) = Polynomial.C r := MvPolynomial.eval₂Hom_C _ _ _
  have hC (r : L K) : H (MvPolynomial.C r) = MvPolynomial.C r := H.commutes r
  change _ = E (H F.val)
  rw [binaryForm_eq_sum_its_monomials h F,map_sum,map_sum]
  unfold originalOppositeAdjugateNumerator
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [binary_monomial_eq_two_powers,ha]
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_X,Polynomial.map_neg,map_mul,map_pow,map_add,hC,hX₀,hX₁,eC,eX₀,eX₁,mul_one,
    map_neg,c,b,z]

theorem original_opposite_inverse_dehom_coeff_has_polynomial_numerator (h t : ℕ)
    (u₀ : ℤ) (ht : (t : ℤ) = 2*(h : ℤ)-u₀)
    (F : BinaryForm (L K) h) (a : Fin (h+1) → K[X])
    (ha : ∀ j, F.val.coeff (binaryCoeffExponent h j) = into K (a j)) (k : ℕ) :
    into K ((originalOppositeAdjugateNumerator K h a).coeff k) =
      (originalCobleOppositeP2Fraction K)^t *
        (originalOppositeBinaryDehom K ((originalCobleOppositeFractionTransform K h u₀).symm F).val).coeff k := by
  let p₂ := originalCobleOppositeP2Fraction K
  let N := originalOppositeAdjugateNumerator K h a
  let E := originalOppositeBinaryDehom K
  let G := (originalCobleOppositeFractionTransform K h u₀).symm F
  have hN := original_opposite_adjugate_numerator_is_literal_dehom K h F a ha
  have hG := congrArg (fun G : BinaryForm (L K) h => E G.val)
    (original_coble_opposite_inverse_has_exact_P2_denominator K h t u₀ ht F)
  change E G.val = E (p₂^(-(t : ℤ)) •
    rulingChange (originalCobleOppositeEvenFraction K) (-originalCobleOppositeOddFraction K)
      (-(originalCobleOppositeZ K*originalCobleOppositeOddFraction K))
      (originalCobleOppositeEvenFraction K) F.val) at hG
  rw [MvPolynomial.smul_eq_C_mul,map_mul,show E (MvPolynomial.C (p₂^(-(t : ℤ)))) =
    Polynomial.C (p₂^(-(t : ℤ))) from MvPolynomial.eval₂Hom_C _ _ _,← hN] at hG
  have hc := congrArg (fun Q : Polynomial (L K) => Q.coeff k) hG
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_map] at hc
  change into K (N.coeff k) = p₂^t*(E G.val).coeff k
  rw [hc,zpow_neg,zpow_natCast,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero t (originalCobleOppositeP2Fraction_ne_zero K)),one_mul]

end EPIPaperISexticProj.E0AlgebraicSpecialization
