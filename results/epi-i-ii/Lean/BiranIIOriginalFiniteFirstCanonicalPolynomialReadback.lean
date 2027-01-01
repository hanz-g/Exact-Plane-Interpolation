import BiranIIOriginalFinitePlaneCanonicalJetSquare
import BiranIINativeOfficialOrdinaryMarkedWeightedKernelReadback
import BiranIIOriginalMovingDirectionGlobalWeightedLine
import EPIPaperIOriginalLabelledPointDisjointness
import EPI.SeamProperSmooth

/-! The actual ORIGINAL first weighted line is identified with the
ordered polynomial proper-point kernel, retaining the actual
upstairs ideal multiplication as the pullback of the SPECIFIC
homogeneous polynomial section. This is the needed native
coefficient relation before reading the near-direction strict
transform. It is not the held arbitrary signed Picard-class
assembly: it concerns the literal canonical first weighted line. -/
namespace BiranII.OriginalFiniteFirstCanonicalPolynomialReadback
open AlgebraicGeometry CategoryTheory Scheme.Modules
open BiranII.OriginalFinitePlaneCanonicalJetSquare
open BiranII.NativeOfficialOrdinaryMarkedWeightedKernelReadback
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.NativeWeightedLineKernel BiranII.NativeIdealLineMultiplication
open BiranII.NativeLinearKernelCokernelSquare BiranII.OriginalSelectedPlaneHomogeneousSections
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalLabelledPointDisjointness EPIPaperI.CriticalOriginalProjectivePlaneProper
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPI.Incidence.Coble.ProperBridge
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra


def ReadAt {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))
    (m : ι → (Spec (CommRingCat.of k) ⟶ Y)) (Q : Y.Modules)
    (n : ι → ℕ) (p : ι → k × k) (D : ℕ) (a : BiranII.Lower k (D+1) → Γ(Q,⊤)) : Prop :=
    let I : Y.IdealSheafData := ⨅ i, (m i).ker
    let β := I.blowupToBase
    let _ : Y.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : I.blowup.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    let K : Y.IdealSheafData := ∏ i, (m i).ker ^ n i
    let H := K.comap β
    let Qup := (pullback β).obj Q
    let L := siteTensor Qup H.sheaf
    ∃ e : Γ(L,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites n p (D+1)),
      ∀ z : Γ(L,⊤), (nativeIdealLineMultiplication H Qup).app ⊤ z =
        ((pullbackPushforwardAdjunction β).unit.app Q).app ⊤ (a (e z).val)

theorem actual_original_finite_first_canonical_polynomial_readback
    (p : ι → k × k) (hp : Function.Injective p) (n : ι → ℕ) (D : ℕ) :
    let _P := originalPlane k
    let π := Proj.toSpecCoeff (grade k)
    let m (i : ι) := originalPointX₀ (p i).1 (p i).2
    let Q := Proj.twistingSheaf (grade k) (D : ℤ)
    ReadAt π m Q n p D fun c => Proj.toTwistingSheaf (grade k) (rfl : (D : ℤ) = D) ⊤
      (formsOfJetCoefficients D c) := by
  classical
  intro P π m Q
  let _ : P.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : SmoothOfRelativeDimension 2 π := smooth_space k 2
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  have hbase (i : ι) : m i ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    originalPointX₀_over_coefficients (p i).1 (p i).2
  have hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  let xs : Fin 3 → MvPolynomial (Fin 3) k := MvPolynomial.X
  have hx (j : Fin 3) : xs j ∈ grade k 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hCov : (⨆ j, Proj.basicOpen (grade k) (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade k) xs (MvPolynomial.irrelevant_eq_span_X (Fin 3) k).le
  have hQ : HasNativeCofinalFrames Q := proj_hasNativeCofinalFrames xs hx hCov (D : ℤ)
  let a := (formsOfJetCoefficients D).trans (actualOriginalFin3HomogeneousGroundSections k D)
  obtain ⟨b,hB⟩ := actual_original_finite_plane_canonical_jet_square k D p n
  exact actual_native_official_ordinary_marked_weighted_kernel_readback
    π m hbase hDistinct Q hQ n a b (BiranII.atSites n p (D+1)) hB

end
end BiranII.OriginalFiniteFirstCanonicalPolynomialReadback
