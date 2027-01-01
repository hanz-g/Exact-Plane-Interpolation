import EPIPaperISexticOriginalCobleActualEulerBranchPoint
import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativeMap

/-! The localized point on the original finite Euler cell, evaluated
through the literal native corrected g-chart Φ, factors through
constantCoeff at the original ordered Γ branch. -/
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
private abbrev J (A : D K) := (originalCobleDVRSecondCenter K (v K)).ideal (U K A)
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev ι (i : ActualE0BranchIndex) : ((K[X])[X]) →+* L K i := algebraMap _ _
private abbrev b (i : ActualE0BranchIndex) := (originalOrderedABranchRead K i).toRingHom

theorem originalCobleDVRActualEulerBranchNativePointRead_factor
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    (originalCobleActualEulerBranchPointRead K i).comp
      (originalCobleDVRActualEulerBranchNativeRingMap K A Q e i) =
        ((b K i).comp e.toRingHom).comp (Polynomial.constantCoeff.comp Q.R.e₁.toRingHom) := by
  let E := originalCobleActualEulerBranchPointRead K i
  let f := (originalCobleActualEulerBranchBaseMap K i).comp e.toRingHom
  let t := ι K i (Polynomial.X-(Polynomial.C Polynomial.X)^2)
  let h := Polynomial.eval₂RingHom f t
  let c := (b K i).comp e.toRingHom
  have hC (z : C K A) : E (f z)=c z :=
    RingHom.congr_fun (originalCobleActualEulerBranchPointRead_original_base K i) (e z)
  have hR : E.comp h=c.comp Polynomial.constantCoeff := by
    apply Polynomial.ringHom_ext
    · intro z
      change E (h (Polynomial.C z))=c (Polynomial.constantCoeff (Polynomial.C z))
      exact (congrArg E (Polynomial.eval₂_C _ _)).trans
        ((hC z).trans (congrArg c Polynomial.coeff_C_zero).symm)
    · change E (h Polynomial.X)=c (Polynomial.constantCoeff Polynomial.X)
      exact (congrArg E (Polynomial.eval₂_X _ _)).trans
        ((originalCobleActualEulerBranchPointRead_zero_slope K i).trans
          ((congrArg c Polynomial.coeff_X_zero).trans (map_zero c)).symm)
  apply RingHom.ext
  intro z
  change E (h (Q.R.e₁ z))=c (Polynomial.constantCoeff (Q.R.e₁ z))
  exact RingHom.congr_fun hR (Q.R.e₁ z)

end EPIPaperISexticProj.E0AlgebraicSpecialization
