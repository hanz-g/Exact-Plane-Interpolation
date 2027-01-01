import EPIPaperIActualOriginalFirstNativeNormalVelocityMinusFour
import EPIPaperIOriginalBinaryEulerObstructionNonzero

/-! Original Lemma 2.4: actual same marked native obstruction space.
For any ordered basepoint-free quadratic Euler pair, choose an actual
twenty-coordinate motion whose native V.equation obstruction is the
actual nonzero Euler unit class on the SAME binary normalization.
The motion does not lie in the first-order sextic lifting kernel.
This is only velocity selection, not a geometric assertion that a
particular constructed disk realizes this velocity's normal class. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.SmoothFiber
open EPI.Incidence.Coble.Cusp EPI.Incidence.Image
open EPI.ActualSiteTensorSection BiranII.OriginalTauFirstPlaneLabels BiranII
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedImmersionCohomology
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix Module
open EPIPaperI.OriginalBinaryQuadraticEulerSequence (originalBinaryEulerLeft originalBinaryEulerRight)
open EPIPaperI.OriginalBinaryNormalQuadraticBoundaryNaturality (originalBinaryNormalObstructionClass)
open EPIPaperI.OriginalBinaryEulerObstructionNonzero
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K}
variable {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q}
variable {W : Ten → Fin 2 → PowerSeries K}

set_option linter.unusedVariables false in
def actualOriginalFirstNativeMotionForBpfEulerPencilProp
    (V : LocalDisk.Cover Y s) (d : Separated (specialList e)) (L : FiberEquation.Limit V W)
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hE : E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
    (hMap : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e)
    (Q₀ Q₁ : MvPolynomial (Fin 2) K)
    (h₀ : Q₀ ∈ homogeneousSubmodule (Fin 2) K 2)
    (h₁ : Q₁ ∈ homogeneousSubmodule (Fin 2) K 2)
    (hCover : Proj.basicOpen (homogeneousSubmodule (Fin 2) K) Q₀ ⊔
      Proj.basicOpen (homogeneousSubmodule (Fin 2) K) Q₁ = ⊤) : Prop :=
    let M := originalFirstNormalWeightedLine K e
    let v := site (point e)
    let P := ProjCoordinates.space K 1
    let O₄ := Proj.twistingSheaf (homogeneousSubmodule (Fin 2) K) (-4)
    let _ : (central e).Over (Spec (CommRingCat.of K)) := ⟨family (specialList e)⟩
    let _ : P.Over (Spec (CommRingCat.of K)) := ⟨ProjCoordinates.ground K 1⟩
    let j : P ⟶ central e := E.inv ≫ (FiberEquation.center V).subschemeι
    let _ : IsClosedImmersion j :=
      inferInstanceAs (IsClosedImmersion (E.inv ≫ (FiberEquation.center V).subschemeι))
    ∃ hj : j.IsOver (Spec (CommRingCat.of K)),
      let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
      let N := (Scheme.Modules.pullback j).obj M
      let b := actualOriginalFirstNormalizedJRestrictionIso K V E hMap
      let f := BiranII.atSites (ordersOf J) v (J.1.toNat+1)
      let iE := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
      let pE := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
      ∃ (eJ : Cohomology M 1 ≃ₗ[K] (BiranII.Targets K (ordersOf J) ⧸ LinearMap.range f))
        (eN : Cohomology M 1 ≃ₗ[K] Coker v J)
        (r₄ : Cohomology M 1 ≃ₗ[K] Cohomology O₄ 1)
        (T : Motion K →ₗ[K] Cohomology O₄ 1)
        (hiE : iE ≫ pE = 0) (hRow : (ShortComplex.mk iE pE hiE).ShortExact)
        (w : Motion K),
        eN = eJ.trans (actualNormalPackedJetCokernelEquiv K v J) ∧
        (∀ x, r₄ x = cohomologyMapBaseLinear K P b.hom 1
          (nativeCohomologyPushforwardBaseLinearEquiv j K N 1
            (cohomologyMapBaseLinear K (central e) (nativePushPullLineUnit j M) 1 x))) ∧
        T = r₄.toLinearMap.comp (eN.symm.toLinearMap.comp (normal v (affine V.equation))) ∧
        Function.Surjective T ∧ Module.finrank K (LinearMap.ker T) = 17 ∧
        T w = originalBinaryNormalObstructionClass K iE pE hiE hRow ∧
        originalBinaryNormalObstructionClass K iE pE hiE hRow ≠ 0 ∧
        ¬ sexticLift v (affine V.equation) w ∧
        r₄ (eN.symm (normal v (affine V.equation) w)) =
          originalBinaryNormalObstructionClass K iE pE hiE hRow ∧
        T w = r₄ (eJ.symm ((LinearMap.range f).mkQ
          ((packTarget K (ordersOf J)).symm (localJets v J (velocityData (affine V.equation) w)))))

end
end EPI.Incidence.Coble.FirstNormalNativeLine
