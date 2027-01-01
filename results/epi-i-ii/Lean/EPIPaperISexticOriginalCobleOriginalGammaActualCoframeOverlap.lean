import EPIPaperISexticOriginalCobleActualEulerCoframeFieldScale

/-! The actual overlap of the two normalization coordinates is the original A chart. Read its
literal form A and twenty-branch polynomial in the genuine reciprocal coordinates. This compares
the prospective coframe factor P²/A⁶, not its identification with a sheaf generator. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj
open scoped BigOperators Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The finite polynomial P read through the genuinely normalized A chart. -/
abbrev originalCobleCoframePolyFiniteA : SrcA K :=
  actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K)

/-- The degree-20 homogeneous product in the reciprocal coordinate Z/X,
read inside the very same original normalization A ring. -/
def originalCobleCoframePolyInfiniteA : SrcA K :=
  ∏ j : ActualE0BranchIndex,
    (1-algebraMap K (SrcA K) (originalCobleEulerAllBranchParameter K j)*aChartTInv K)

/-- The displayed first plane coordinate A in the finite binary frame. -/
def originalCobleCoframeFormFiniteA : SrcA K :=
  paramPolynomial (algebraMap K (SrcA K)) (aChartT K) (formA K)

/-- The same original coordinate A in the reciprocal binary frame. -/
def originalCobleCoframeFormInfiniteA : SrcA K :=
  MvPolynomial.eval₂Hom (algebraMap K (SrcA K))
    (fun j : Fin 2 => if j=0 then 1 else aChartTInv K) (formA K)

theorem originalCobleCoframePolyActualOverlap :
    originalCobleCoframePolyInfiniteA K =
      (aChartTInv K)^20 * originalCobleCoframePolyFiniteA K := by
  classical
  let c : K →+* SrcA K := algebraMap K (SrcA K)
  let y := aChartT K
  let x := aChartTInv K
  let a := originalCobleEulerAllBranchParameter K
  let f := actualAChartXZPolynomial K
  have hx : x*y=1 := (mul_comm x y).trans (aChartT_mul_inv K)
  have hF : originalCobleCoframePolyFiniteA K = ∏ j : ActualE0BranchIndex, (y-c (a j)) := by
    change f (∏ j : ActualE0BranchIndex, (Polynomial.X-Polynomial.C (a j))) = _
    have hC (r : K) : f (Polynomial.C r) = c r := f.commutes r
    have hX : f Polynomial.X = y := actualAChartXZPolynomial_X K
    simp only [map_prod,map_sub,hX,hC]
  have hCard : (Finset.univ : Finset ActualE0BranchIndex).card = 20 := by decide
  calc
    originalCobleCoframePolyInfiniteA K = ∏ j : ActualE0BranchIndex, x*(y-c (a j)) := by
      apply Finset.prod_congr rfl
      intro j _
      change 1-c (a j)*x = x*(y-c (a j))
      rw [mul_sub,hx,mul_comm x (c (a j))]
    _ = (∏ _j : ActualE0BranchIndex, x) * ∏ j : ActualE0BranchIndex, (y-c (a j)) :=
      Finset.prod_mul_distrib
    _ = _ := by rw [Finset.prod_const,hCard,hF]

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleCoframeFormActualOverlap :
    originalCobleCoframeFormInfiniteA K =
      (aChartTInv K)^6 * originalCobleCoframeFormFiniteA K := by
  let E : Poly K →+* SrcA K := MvPolynomial.eval₂Hom (algebraMap K (SrcA K))
    (fun j : Fin 2 => if j=0 then 1 else aChartTInv K)
  let x := aChartTInv K
  let y := aChartT K
  have hx : x*y=1 := (mul_comm x y).trans (aChartT_mul_inv K)
  have hX : E (coordX K) = 1 := MvPolynomial.eval₂Hom_X' _ _ _
  have hZ : E (coordZ K) = x := MvPolynomial.eval₂Hom_X' _ _ _
  have hr : E (formA K) = x^4 := by
    simp only [formA,map_mul,map_pow,hX,hZ,one_pow,one_mul]
  change E (formA K) = x^6 * paramPolynomial (algebraMap K (SrcA K)) y (formA K)
  rw [hr,param_A]
  calc
    x^4 = x^4*(x*y)^2 := by rw [hx,one_pow,mul_one]
    _ = _ := by ring

/-- Cross-multiplied coframe-factor transition in the actual original
normalization A intersection. Its two A denominators are powers of
units, supplied by the native reciprocal-coordinate computation. -/
theorem originalCobleCoframeActualOverlap_cross :
    (originalCobleCoframePolyInfiniteA K)^2 * (originalCobleCoframeFormFiniteA K)^6 =
      (aChartTInv K)^4 * (originalCobleCoframePolyFiniteA K)^2 *
        (originalCobleCoframeFormInfiniteA K)^6 := by
  rw [originalCobleCoframePolyActualOverlap,originalCobleCoframeFormActualOverlap]
  ring

end EPIPaperISexticProj.E0AlgebraicSpecialization
