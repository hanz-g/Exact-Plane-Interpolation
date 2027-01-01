import EPIPaperISexticOriginalCobleActualEulerBranchLocalization
import EPIPaperISexticOriginalCobleDVRActualGammaAFiniteEulerOrderedData
import EPIPaperISexticOriginalCobleDVRActualGammaAFrameCommonDefsTau

/-! Exact corrected g-chart ring of the original specified marked family. The base is the actual
Γ_A quotient via the same chosen frame, and the ordered native quotient already reads τ/g as its
polynomial variable. Its finite Euler-coordinate change sends that variable to z-y². This is not
the global polynomial cell-arrow comparison. -/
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
private abbrev B (A : D K) (Q : Q₀ K A) := nativeExceptionalChartRing (J K A) Q.s
private abbrev r (A : D K) := originalCobleDVRActualGammaAFrameUnitSection K A
private abbrev u₀ (A : D K) := r K A (originalCobleDVRActualGammaAFrameNativeRadius K)
private abbrev L (i : ActualE0BranchIndex) := originalCobleActualEulerBranchLocalRing K i
private abbrev ι (i : ActualE0BranchIndex) : ((K[X])[X]) →+* L K i := algebraMap _ _
private abbrev d (i : ActualE0BranchIndex) := originalCobleActualEulerBranchDenominator K i
private abbrev y : (K[X])[X] := Polynomial.C Polynomial.X
private abbrev z : (K[X])[X] := Polynomial.X
private abbrev a := originalCobleEulerAllBranchParameter K

def originalCobleDVRActualEulerBranchNativeRingMap
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    B K A Q →+* L K i :=
  (Polynomial.eval₂RingHom ((originalCobleActualEulerBranchBaseMap K i).comp e.toRingHom)
    (ι K i (z K-(y K)^2))).comp Q.R.e₁.toRingHom

theorem originalCobleDVRActualEulerBranchNativeRingMap_base
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex)
    (x : C K A) :
    originalCobleDVRActualEulerBranchNativeRingMap K A Q e i
      (nativeExceptionalChartBase (J K A) Q.s x) =
      originalCobleActualEulerBranchBaseMap K i (e x) := by
  let f := (originalCobleActualEulerBranchBaseMap K i).comp e.toRingHom
  change (Polynomial.eval₂RingHom f (ι K i (z K-(y K)^2)))
    (Q.R.e₁ (nativeExceptionalChartBase (J K A) Q.s x)) = f x
  rw [Q.R.e₁C x]
  exact Polynomial.eval₂_C _ _

theorem originalCobleDVRActualEulerBranchNativeRingMap_slope
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (i : ActualE0BranchIndex) :
    originalCobleDVRActualEulerBranchNativeRingMap K A Q e i
      (nativeExceptionalChartQuotient (J K A) Q.s (reesChartRatio (J K A) Q.s Q.t)) =
      ι K i (z K-(y K)^2) := by
  let f := (originalCobleActualEulerBranchBaseMap K i).comp e.toRingHom
  change (Polynomial.eval₂RingHom f (ι K i (z K-(y K)^2)))
    (Q.R.e₁ (nativeExceptionalChartQuotient (J K A) Q.s
      (reesChartRatio (J K A) Q.s Q.t))) = _
  rw [Q.R.e₁X]
  exact Polynomial.eval₂_X _ _

theorem originalCobleDVRActualEulerBranchNativeRingMap_same_frame
    (A : D K) (Q : Q₀ K A) (i : ActualE0BranchIndex) :
    ∃ e : C K A ≃+* SrcA K,
      Spec.map (CommRingCat.ofHom e.toRingHom)≫
        originalCobleDVRSecondCenterAffineChart K (v K) (U K A) =
          originalCobleGammaConormalAChart K ∧
      let Φ := originalCobleDVRActualEulerBranchNativeRingMap K A Q e i
      (d K i).eval₂ (Polynomial.evalRingHom (a K i)) ((a K i)^2) ≠ 0 ∧
      ∃ c : L K i, IsUnit c ∧
        Φ (nativeExceptionalChartQuotient (J K A) Q.s
          (algebraMap Γ(originalCobleDVRFirstGlued K (v K),(U K A).val)
            (actualReesChart (J K A) Q.s) (u₀ K A))) =
          ι K i (y K-Polynomial.C (Polynomial.C (a K i)))*c ∧
        Φ (nativeExceptionalChartQuotient (J K A) Q.s
          (reesChartRatio (J K A) Q.s Q.t)) = ι K i (z K-(y K)^2) := by
  obtain ⟨e,he,hΓ⟩ := originalCobleDVRActualGammaAFrameUnitSection_original_coefficient_iso K A
  let Φ := originalCobleDVRActualEulerBranchNativeRingMap K A Q e i
  let P := originalCobleActualEulerBranchOtherFactors K i
  let ε := originalCobleActualEulerBranchBaseMap K i
  have hU : e (Ideal.Quotient.mk (J K A) (u₀ K A))=originalCobleCoframePolyFiniteA K :=
    (he (originalCobleDVRActualGammaAFrameNativeRadius K)).trans A.radius
  refine ⟨e,hΓ,originalCobleActualEulerBranchDenominator_at_branch_ne_zero K i,
    ⟨ι K i (Polynomial.C P),(originalCobleActualEulerBranchLocal_units K i).2,?_,
      originalCobleDVRActualEulerBranchNativeRingMap_slope K A Q e i⟩⟩
  change Φ (nativeExceptionalChartBase (J K A) Q.s (Ideal.Quotient.mk (J K A) (u₀ K A)))=_
  exact (originalCobleDVRActualEulerBranchNativeRingMap_base K A Q e i _).trans
    ((congrArg ε hU).trans (originalCobleActualEulerBranchBaseMap_radius K i))

end EPIPaperISexticProj.E0AlgebraicSpecialization
