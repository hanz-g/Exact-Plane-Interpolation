import EPIPaperISexticOriginalCobleDVRActualEulerBranchNativeMap
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCoeffScalar

/-! The exact radius factor is valid for every coefficient isomorphism
over the actual Γ_A arrow. This removes any need to identify different
existential choices in the eventual physical branch/ambient comparison. -/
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
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev u₀ (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev ι (i : ActualE0BranchIndex) : ((K[X])[X]) →+* L K i := algebraMap _ _

theorem originalCobleDVRActualEulerBranchNativeRingMap_radius_of_over_GammaA
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K) :
    originalCobleDVRActualEulerBranchNativeRingMap K A Q e i
      (nativeExceptionalChartQuotient (J K A) Q.s
        (algebraMap Γ(originalCobleDVRFirstGlued K (v K),(U K A).val)
          (actualReesChart (J K A) Q.s) (u₀ K A))) =
      ι K i (Polynomial.C Polynomial.X-Polynomial.C (Polynomial.C (originalCobleEulerAllBranchParameter K i))) *
        ι K i (Polynomial.C (originalCobleActualEulerBranchOtherFactors K i)) := by
  let Φ := originalCobleDVRActualEulerBranchNativeRingMap K A Q e i
  let ε := originalCobleActualEulerBranchBaseMap K i
  let b := originalCobleDVRActualGammaAFrameNativeRadius K
  let q := Ideal.Quotient.mk (J K A)
  have hU : e (q (u₀ K A))=originalCobleCoframePolyFiniteA K :=
    (originalCobleDVRActualGammaAFrameCoeff_actual_section K A e he b).trans A.radius
  change Φ (nativeExceptionalChartBase (J K A) Q.s (q (u₀ K A)))=_
  exact (originalCobleDVRActualEulerBranchNativeRingMap_base K A Q e i _).trans
    ((congrArg ε hU).trans (originalCobleActualEulerBranchBaseMap_radius K i))

end EPIPaperISexticProj.E0AlgebraicSpecialization
