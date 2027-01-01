import EPIPaperISexticOriginalCobleDVRActualGammaAFrameUnitSections

/-! Evaluate the actual chosen α in the genuine coefficient quotient
of the same moving Γ_A affine at the exact original ordered contact.
The numerical scalar is the original formA^6, i.e. a^12. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev C := originalCobleActualGammaAFiniteEulerChart K
private abbrev B := originalCobleActualGammaAFiniteEulerRing K (C K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev s (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev J (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev ψ := originalCobleActualGammaAFiniteEulerCoeff K (C K)

theorem original_coble_actual_ordered_contact_alpha_coefficient
    (A : D K) (e : OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A) ≃+* SrcA K)
    (he : ∀ a : B K, e (Ideal.Quotient.mk (J K A) (s K A a)) = ψ K a)
    (i : ActualE0BranchIndex) :
    originalOrderedABranchRead K i (e (Ideal.Quotient.mk (J K A) (s K A A.α))) =
      (originalCobleEulerAllBranchParameter K i)^12 := by
  let η := originalOrderedABranchRead K i
  let a := originalCobleEulerAllBranchParameter K i
  have hT : η (aChartT K) = a :=
    (congrArg η (actualAChartXZPolynomial_X K).symm).trans
      ((originalOrderedABranchRead_polynomial K i (Polynomial.X : K[X])).trans (Polynomial.eval_X))
  have hα : ψ K A.α = (aChartT K)^12 := by
    rw [A.alpha]
    unfold originalCobleCoframeFormFiniteA
    simp only [formA,map_mul,map_pow,param_X,param_Z,one_pow,mul_one,← pow_mul]
  calc
    _ = η (ψ K A.α) := congrArg η (he A.α)
    _ = η ((aChartT K)^12) := congrArg η hα
    _ = η (aChartT K)^12 := map_pow η _ _
    _ = a^12 := congrArg (·^12) hT

end EPIPaperISexticProj.E0AlgebraicSpecialization
