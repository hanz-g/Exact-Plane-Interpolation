import EPIPaperIActualOriginalFirstNativeMotionForBpfEulerPencilData
import EPIPaperIActualNativeBpfEulerMotionWitness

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

theorem actual_original_first_native_motion_for_bpf_euler_pencil
    (V : LocalDisk.Cover Y s) (d : Separated (specialList e)) (L : FiberEquation.Limit V W)
    (E : (FiberEquation.center V).subscheme ≅ ProjCoordinates.space K 1)
    (hE : E.hom ≫ ProjCoordinates.ground K 1 = SmoothFiber.centerMap V)
    (hMap : (E.inv ≫ (FiberEquation.center V).subschemeι) ≫ BlowCenter.down (specialList e) =
      actualOriginalMarkedSexticToPlane K e)
    (Q₀ Q₁ : MvPolynomial (Fin 2) K)
    (h₀ : Q₀ ∈ homogeneousSubmodule (Fin 2) K 2)
    (h₁ : Q₁ ∈ homogeneousSubmodule (Fin 2) K 2)
    (hCover : Proj.basicOpen (homogeneousSubmodule (Fin 2) K) Q₀ ⊔
      Proj.basicOpen (homogeneousSubmodule (Fin 2) K) Q₁ = ⊤) :
    actualOriginalFirstNativeMotionForBpfEulerPencilProp K V d L E hE hMap Q₀ Q₁ h₀ h₁ hCover := by
  unfold actualOriginalFirstNativeMotionForBpfEulerPencilProp
  intro M v P O₄ oX oP j hClosed
  let _ : (central e).Over (Spec (CommRingCat.of K)) := oX
  let _ : P.Over (Spec (CommRingCat.of K)) := oP
  let _ : IsClosedImmersion j := hClosed
  obtain ⟨hj,hV⟩ := actual_original_first_native_normal_velocity_minus_four K V d L E hE hMap
  refine ⟨hj,?_⟩
  let _ : j.IsOver (Spec (CommRingCat.of K)) := hj
  obtain ⟨eJ,eN,_r,r₄,T,_B,hE₀,_hr,_hAlign,hr₄,hT,hSur,hKer,hLift,hJets,_hPair⟩ := hV
  obtain ⟨hiE,hRow,w,hw,hEta,hTransverse⟩ :=
    actual_native_bpf_euler_motion_witness K v (affine V.equation)
      Q₀ Q₁ h₀ h₁ hCover T hSur hLift
  let iE := originalBinaryEulerLeft K Q₀ Q₁ h₀ h₁
  let pE := originalBinaryEulerRight K Q₀ Q₁ h₀ h₁
  let η : Cohomology O₄ 1 := originalBinaryNormalObstructionClass K iE pE hiE hRow
  have hSame : r₄ (eN.symm (normal v (affine V.equation) w)) = η :=
    (DFunLike.congr_fun hT w).symm.trans hw
  exact ⟨eJ,eN,r₄,T,hiE,hRow,w,hE₀,hr₄,hT,hSur,hKer,hw,hEta,hTransverse,hSame,hJets w⟩

end
end EPI.Incidence.Coble.FirstNormalNativeLine
