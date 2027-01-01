import EPIPaperISexticOriginalCobleActualGammaAConductorComplementCorrection

/-! Clear the genuine marked Euler denominator inside the original A
coefficient ring, then carry that exact equality to every actual affine
Γ overlap. The principal-part equality is not compared by choosing a
new embedding of that overlap into a rational function field. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev L := actualAChartXZPolynomial K
private abbrev η := literalRatPointSource K
private abbrev φ := algebraMap K[X] (RatFunc K)
private abbrev a (i : Fin 3) := originalCobleEulerPoleParameter K i
private abbrev V (i : Fin 3) : K[X] := Polynomial.X-Polynomial.C (a K i)
private abbrev Q : K[X] := V K 0*V K 1*V K 2
private abbrev N : K[X] := Polynomial.X-Polynomial.C (a K 0+a K 1+a K 2)

theorem originalCobleActualGammaA_Euler_cleared_in_literal_SrcA
    (J P : SrcA K) (h : η K J=(η K P)^2*originalCobleActualEulerThreePoleRational K) :
    J*L K (Q K)=P^2*L K (N K) := by
  have hn (x : K) : φ K (Polynomial.X-Polynomial.C x) ≠ 0 := fun hz =>
    Polynomial.X_sub_C_ne_zero x ((RatFunc.algebraMap_injective K) (hz.trans (map_zero (φ K)).symm))
  have hQ : φ K (Q K) ≠ 0 := by
    change φ K (V K 0*V K 1*V K 2) ≠ 0
    rw [map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero (hn _) (hn _)) (hn _)
  apply literalRatPointSource_injective K
  calc
    _ = η K J * φ K (Q K) :=
      (map_mul (η K) _ _).trans (congrArg (fun z => η K J*z) (originalCobleActualA_polynomial_rational K (Q K)))
    _ = ((η K P)^2*(φ K (N K)/φ K (Q K)))*φ K (Q K) :=
      congrArg (fun z => z*φ K (Q K)) h
    _ = (η K P)^2*φ K (N K) :=
      (mul_assoc _ _ _).trans (congrArg (fun z => (η K P)^2*z) (div_mul_cancel₀ _ hQ))
    _ = _ := ((map_mul (η K) _ _).trans (congrArg₂ (· * ·) (map_pow (η K) _ _)
      (originalCobleActualA_polynomial_rational K (N K)))).symm

theorem originalCobleActualGammaA_Euler_correction_under_affine_read
    {A : Type u} [CommRing A] (r : SrcA K →+* A) (J P : SrcA K) (c : A)
    (h : η K J=(η K P)^2*originalCobleActualEulerThreePoleRational K)
    (hQ : IsUnit (r (L K (Q K)))) (hc : c*r (L K (Q K))=r (L K (N K))) :
    r J=(r P)^2*c := by
  have h' := originalCobleActualGammaA_Euler_cleared_in_literal_SrcA K J P h
  apply hQ.mul_right_cancel
  calc
    _ = r (J*L K (Q K)) := (map_mul r _ _).symm
    _ = r (P^2*L K (N K)) := congrArg r h'
    _ = (r P)^2*(c*r (L K (Q K))) :=
      (map_mul r _ _).trans (congrArg₂ (· * ·) (map_pow r _ _) hc.symm)
    _ = _ := (mul_assoc _ _ _).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
