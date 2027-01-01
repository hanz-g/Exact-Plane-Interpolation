import BiranIIOriginalFinitePlaneJetSquare
import BiranIINativeOfficialOrdinaryMarkedSignedKernel
import BiranIIOriginalPlaneNonnegativeEulerInputs
import BiranIIOriginalFiniteTwoStageEulerGeometry

/-! Paper II q:7 and q:13, the actual first marked blowup. Every
representative of the SAME signed original divisor class has global
sections given by the literal proper-point polynomial Hasse kernel.
It handles order -1 by the previously proved actual exceptional
cancellation, and retains the actual global ideal multiplication
under the one polynomial source isomorphism. This says nothing
about the second-stage near-direction conditions. -/
namespace BiranII.OriginalFinitePlaneSignedPolynomialKernel
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.OriginalFinitePlaneJetSquare
open BiranII.NativeOfficialOrdinaryMarkedSignedKernel
open BiranII.NativeClosedLineDiagram BiranII.NativeWeightedLineKernel
open BiranII.NativeLinearKernelCokernelSquare BiranII.NativeIdealLineMultiplication
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.OriginalPlaneNonnegativeEulerInputs
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalLabelledPointDisjointness EPIPaperI.CriticalOriginalProjectivePlaneProper
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.Incidence.Coble.ProperBridge
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

def SignedAt {k : Type u} [Field k] {P : Scheme.{u}} {ι : Type v} [Fintype ι]
    (π : P ⟶ Spec (CommRingCat.of k)) (m : ι → (Spec (CommRingCat.of k) ⟶ P))
    (Q : P.Modules) (QB : InvertibleSheaf P)
    (n : ι → ℤ) (D : ℕ) (p : ι → k × k) : Prop :=
    let I : P.IdealSheafData := ⨅ i, (m i).ker
    let X := I.blowup
    let β := I.blowupToBase
    let v (i : ι) := (n i).toNat
    let K : P.IdealSheafData := ∏ i, (m i).ker ^ v i
    let _ : P.Over (Spec (CommRingCat.of k)) := ⟨π⟩
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨β ≫ π⟩
    let T := nativeGroundWeightedTupleEval k Finset.univ (fun i => (m i).ker) v Q
    ∃ hCart : ∀ i, ((m i).ker.comap β).IsEffectiveCartier,
      let C := LineBundleClass.pullback β (mk QB) *
        (∏ i, mk (hCart i).toInvertibleSheaf ^ n i)
      (∃ M : InvertibleSheaf X, mk M = C ∧ HasNativeCofinalFrames M.obj) ∧
      ∃ (a : Γ(Q,⊤) ≃ₗ[k] BiranII.Lower k (D+1))
        (b : (∀ j : (Finset.univ : Finset ι),
          Γ(nativePushPullLine (((m j.val).ker ^ v j.val).subschemeι) Q,⊤))
            ≃ₗ[k] BiranII.Targets k v),
        (∀ x : Γ(Q,⊤), b (T x) = BiranII.atSites v p (D+1) (a x)) ∧
        ∀ (N : InvertibleSheaf X), mk N = C →
          ∃ E : Γ(N.obj,⊤) ≃ₗ[k] Γ(siteTensor Q K.sheaf,⊤),
            ∃ e : Γ(N.obj,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites v p (D+1)),
              ∀ x, (e x).val = a ((nativeIdealLineMultiplication K Q).app ⊤ (E x))

private theorem combine {k : Type u} [Field k] {P : Scheme.{u}} {ι : Type v} [Fintype ι]
    (π : P ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 2 π] [IsProper π]
    (m : ι → (Spec (CommRingCat.of k) ⟶ P))
    (Q : P.Modules) (hQ : HasNativeCofinalFrames Q)
    (n : ι → ℤ) (D : ℕ) (p : ι → k × k)
    (hbase : ∀ i, m i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)))
    (hn : ∀ i, -1 ≤ n i)
    (sq :
      let _ : P.Over (Spec (CommRingCat.of k)) := ⟨π⟩
      let v (i : ι) := (n i).toNat
      let T := nativeGroundWeightedTupleEval k Finset.univ (fun i => (m i).ker) v Q
      ∃ (a : Γ(Q,⊤) ≃ₗ[k] BiranII.Lower k (D+1))
        (b : (∀ j : (Finset.univ : Finset ι),
          Γ(nativePushPullLine (((m j.val).ker ^ v j.val).subschemeι) Q,⊤))
            ≃ₗ[k] BiranII.Targets k v),
        ∀ x : Γ(Q,⊤), b (T x) = BiranII.atSites v p (D+1) (a x)) :
    SignedAt π m Q ⟨Q,actual_native_cofinal_line_isInvertible Q hQ⟩ n D p := by
  classical
  unfold SignedAt
  intro I X β v K overP overX T
  let _ : P.Over (Spec (CommRingCat.of k)) := overP
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  obtain ⟨hCart,hRep,hKer⟩ := actual_native_official_ordinary_marked_signed_kernel
    π m hbase hDistinct Q hQ n hn
  obtain ⟨a,b,hSq⟩ := sq
  let g := BiranII.atSites v p (D+1)
  let e := nativeLinearKernelEquivOfSquare T g a b hSq
  refine ⟨hCart,hRep,a,b,hSq,?_⟩
  intro N hN
  obtain ⟨E,eN,hE⟩ := hKer N hN
  refine ⟨E,eN.trans e,?_⟩
  intro x
  exact (actual_native_linear_kernel_square T g a b hSq (eN x)).trans
    (congrArg a (hE x))


theorem actual_original_finite_plane_signed_polynomial_kernel
    (k : Type u) [Field k] (D : ℕ)
    {ι : Type v} [Fintype ι] (p : ι → k × k) (hp : Function.Injective p)
    (n : ι → ℤ) (hn : ∀ i, -1 ≤ n i) :
    let P := originalPlane k
    let π := Proj.toSpecCoeff (grade k)
    let Q := Proj.twistingSheaf (grade k) (D : ℤ)
    let QB : InvertibleSheaf P :=
      ⟨Q,actual_native_cofinal_line_isInvertible Q
        (actual_original_plane_nonnegative_cofinal k D)⟩
    let m (i : ι) : Spec (CommRingCat.of k) ⟶ P :=
      originalPointX₀ (p i).1 (p i).2
    SignedAt π m Q QB n D p := by
  classical
  intro _P π Q _QB m
  let _ : SmoothOfRelativeDimension 2 π := smooth_space k 2
  let _ : IsProper π := original_projective_plane_to_coefficient_isProper k
  have hbase (i : ι) : m i ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    originalPointX₀_over_coefficients (p i).1 (p i).2
  have hDistinct : Function.Injective (fun i => m i (⊥ : PrimeSpectrum k)) := by
    intro i j h
    exact hp (original_point_eq_forces_coordinates (p i).1 (p i).2 (p j).1 (p j).2
      (⊥ : PrimeSpectrum k) (⊥ : PrimeSpectrum k) h)
  exact combine π m Q (actual_original_plane_nonnegative_cofinal k D) n D p hbase hDistinct hn
    (actual_original_finite_plane_jet_square k D p (fun i => (n i).toNat))

end
end BiranII.OriginalFinitePlaneSignedPolynomialKernel
