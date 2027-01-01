import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCoeffScalar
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
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev κ (A : D K) := originalCobleDVRSecondCentreActualKRing K (v K) (U K A)
private abbrev δ (A : D K) := originalCobleDVRActualGammaAFiniteEulerDelta K A

omit [CharZero K] [IsAlgClosed K] in
/-- Restricting a polynomial shear to the zero section evaluates the
translated coordinate at the displacement, over the same coefficient map. -/
theorem finiteEuler_zero_section {C T : Type u} [CommRing C] [Algebra K C] [CommRing T]
    [Algebra K T] (δ : C) (e : C ≃+* T) (y : T)
    (hK : ∀ c, e (algebraMap K C c) = algebraMap K T c) (hδ : e δ = y) :
    (e.toRingHom.comp Polynomial.constantCoeff).comp
      (standardBinaryFiniteEulerPolynomialMap K C δ) = Polynomial.eval₂RingHom (algebraMap K T) y := by
  have hc (z : C) : Polynomial.constantCoeff (Polynomial.C z) = z := Polynomial.coeff_C_zero
  have hx : Polynomial.constantCoeff (Polynomial.X : C[X]) = 0 := Polynomial.coeff_X_zero
  let f := standardBinaryFiniteEulerPolynomialMap K C δ
  apply Polynomial.ringHom_ext
  · intro c
    change e (Polynomial.constantCoeff (f (Polynomial.C c))) = _
    rw [show f (Polynomial.C c) = Polynomial.C (algebraMap K C c) from Polynomial.eval₂_C _ _,
      hc, hK]
    exact (Polynomial.eval₂_C _ _).symm
  · change e (Polynomial.constantCoeff (f Polynomial.X)) = _
    rw [show f Polynomial.X = Polynomial.X + Polynomial.C δ from Polynomial.eval₂_X _ _,
      map_add, hx, hc, zero_add, hδ]
    exact (Polynomial.eval₂_X _ _).symm

def originalCobleGammaAFiniteEulerSquareRead : K[X] →+* SrcA K :=
  Polynomial.eval₂RingHom (algebraMap K (SrcA K)) ((aChartT K)^2)

theorem originalCobleDVRActualGammaASeamShear_exact
    (A : D K) (e : C K A ≃+* SrcA K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K) :
    let _ : Algebra K (C K A) := (κ K A).toAlgebra
    (e.toRingHom.comp Polynomial.constantCoeff).comp
      (standardBinaryFiniteEulerPolynomialMap K (C K A) (δ K A)) =
        originalCobleGammaAFiniteEulerSquareRead K := by
  let _ : Algebra K (C K A) := (κ K A).toAlgebra
  exact finiteEuler_zero_section K (δ K A) e ((aChartT K)^2)
    (originalCobleDVRActualGammaAFrameCoeff_actual_scalar K A e he)
    (originalCobleDVRActualGammaAFrameCoeff_actual_delta K A e he)

end EPIPaperISexticProj.E0AlgebraicSpecialization
