import EPIPaperISexticOriginalCobleDVRSecondActualEulerFiniteSeamCell
import EPIPaperISexticOriginalCobleDVRSecondActualEulerQuadraticSeam
import EPIPaperICobleActualSquareGraphEval

/-! The actual original closed Γ seam has on the actual reciprocal
Euler cell C_{0,1} the scheme equation w-x², not merely the
pointwise equality. Both projections and the affine open
pullback square are computed on the genuine original W. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart TopologicalSpace
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev Γ₀ := OriginalCobleActualStrictTransform K
private abbrev e := originalCobleStrictTransformIsoSource K
private abbrev s := originalCobleDVRSecondCentralGammaToW K (v K)
private abbrev c := originalCobleDVRSecondActualEulerPolynomialCell K 0 1
private abbrev x := standardBinaryPolynomialChartArrow K 0
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)

abbrev originalCobleDVRSecondActualEulerReciprocalSeamCellArrow :
    Spec (CommRingCat.of (K[X])) ⟶ Spec (CommRingCat.of ((K[X])[X])) :=
  M (eulerSquareGraphEval K)
abbrev originalCobleDVRSecondActualEulerReciprocalSeamGammaChart :
    Spec (CommRingCat.of (K[X])) ⟶ Γ₀ K :=
  x K≫(e K).inv
private abbrev a := originalCobleDVRSecondActualEulerReciprocalSeamCellArrow K
private abbrev b := originalCobleDVRSecondActualEulerReciprocalSeamGammaChart K

theorem originalCobleDVRSecondActualEulerReciprocalSeamCell_comm :
    b K ≫ s K = a K ≫ c K :=
  (squareGraphCell K 0 1 (originalCobleDVRSecondActualEulerSeamQuadraticMap_X K)).w.symm

theorem originalCobleDVRSecondActualEulerReciprocalSeamCell_cartesian :
    IsPullback (a K) (b K) (c K) (s K) :=
  squareGraphCell K 0 1 (originalCobleDVRSecondActualEulerSeamQuadraticMap_X K)

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleDVRSecondActualEulerReciprocalSeamCell_native_kernel :
    RingHom.ker (eulerSquareGraphEval K)=
      Ideal.span (Set.singleton (Polynomial.X-Polynomial.C ((Polynomial.X : K[X])^2))) :=
  eulerSquareGraphEval_kernel K

end EPIPaperISexticProj.E0AlgebraicSpecialization
