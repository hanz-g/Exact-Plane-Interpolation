import EPIPaperISexticOriginalCobleDVRActualGammaASeamShear
import EPIPaperISexticOriginalCobleDVRActualGammaATranslatedFrameCoeffScalar
import EPIPaperICobleStandardBinaryFiniteEulerPolynomialArrow

/-! On the actual finite chosen corrected g chart the old seam is
constantCoeff, so the prescribed same-frame Euler shear restricts to
the actual square of the original normalized coordinate. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualTranslatedEulerCechArc K (1 : K)
private abbrev D := OriginalCobleDVRActualGammaATranslatedEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaATranslatedFrameUnitOpen K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev κ (A : D K) := originalCobleDVRSecondCentreActualKRing K (v K) (U K A)
private abbrev δ (A : D K) := originalCobleDVRActualGammaATranslatedFiniteEulerDelta K A

def originalCobleGammaATranslatedFiniteEulerSquareRead : K[X] →+* SrcA K :=
  Polynomial.eval₂RingHom (algebraMap K (SrcA K)) ((aChartT K+1)^2)

theorem originalCobleDVRActualGammaATranslatedSeamShear_exact
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K) :
    let _ : Algebra K (C K A) := (κ K A).toAlgebra
    (e.toRingHom.comp Polynomial.constantCoeff).comp
      (standardBinaryFiniteEulerPolynomialMap K (C K A) (δ K A)) =
        originalCobleGammaATranslatedFiniteEulerSquareRead K := by
  let _ : Algebra K (C K A) := (κ K A).toAlgebra
  exact finiteEuler_zero_section K (δ K A) e ((aChartT K+1)^2)
    (originalCobleDVRActualGammaATranslatedFrameCoeff_actual_scalar K A e he)
    (originalCobleDVRActualGammaATranslatedFrameCoeff_actual_delta K A e he)

end EPIPaperISexticProj.E0AlgebraicSpecialization
