import BiranIIOriginalFiniteTwoStageRealIntersection
import BiranIINativeRealWeilIntersection

/-! Exact original actual real-nef bound 0 ≤ P(D−F) ≤ P(D), with
signed original orders and actual coordinates of the same moving
divisor. No nef assumption on the moving part is needed here:
effectivity of F and D−F suffices for the given actual real P. -/
namespace BiranII.OriginalFiniteTwoStageNativeMovingRealBounds
open AlgebraicGeometry CategoryTheory Scheme.Modules TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageEulerGeometry
open BiranII.OriginalPlaneNonnegativeEulerInputs
open BiranII.OriginalFiniteTwoStageSignedEuler
open BiranII.NativeCofinalLineOfficialInvertible EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry BigOperators TensorProduct
set_option autoImplicit false
noncomputable section
universe u w z
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {ρ : Type z} [Fintype ρ]


open BiranII.OriginalFiniteTwoStageInversePicardIntersection
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open BiranII.OriginalFiniteSecondMarkedProjectivity
open BiranII.OriginalFiniteSecondMarkedFactorialDimension
open TauCeti.AlgebraicGeometry.Chow

open BiranII.OriginalFiniteTwoStageSignedPicardIntersection



open BiranII.OriginalFiniteTwoStageRealIntersection
open BiranII.NativeRealWeilIntersection
open SchemeWeilDivisor

theorem actual_original_finite_two_stage_native_moving_real_bounds [CharZero k]
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let X₁ := (originalFiniteProjectiveCenter p).blowup
    let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
    let I₂ : X₁.IdealSheafData := ⨅ r, (q r).ker
    let X₂ := I₂.blowup
    let β₂ := I₂.blowupToBase
    let π₂ := β₂ ≫ originalGlobalFirstGround p
    let _ : X₂.Over (Spec (CommRingCat.of k)) := ⟨π₂⟩
    ∃ (hInt : IsIntegral X₂) (hProj : X₂.IsProjectiveOver k)
      (hFact : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x))
      (hdim : topologicalKrullDim X₂ ≤ 2)
      (hNoeth : IsNoetherian X₂)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((q r).ker.comap β₂).IsEffectiveCartier),
      let _ : IsNoetherian X₂ := hNoeth
      let _ : IsIntegral X₂ := hInt
      let _ : X₂.IsProjectiveOver k := hProj
      let _ : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFact
      let C := originalFiniteTwoStageSignedClass p q hCart₁ hCart₂
      let c := Scheme.CartierDivisor.weilToLineBundleClassHom X₂
      ∀ (a : ι → ℝ) (b : ρ → ℝ),
      let N := originalFiniteTwoStageRealClass p q hCart₁ hCart₂ 1 a b
      (∀ η : CodimensionOnePoint X₂,
        0 ≤ ((classIntersectionForm k hdim).baseChange ℝ) N
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (primeDivisorClass η))) →
      ∀ (D F : SchemeWeilDivisor X₂), 0 ≤ F → F ≤ D →
      ∀ (d dM : ℤ) (u uM : ι → ℤ) (v vM : ρ → ℤ),
        (c D).toMul = C d u v → (c (D-F)).toMul = C dM uM vM →
        0 ≤ (dM : ℝ) - (∑ i, a i*(uM i : ℝ)) - ∑ r, b r*(vM r : ℝ) ∧
        (dM : ℝ) - (∑ i, a i*(uM i : ℝ)) - ∑ r, b r*(vM r : ℝ) ≤
          (d : ℝ) - (∑ i, a i*(u i : ℝ)) - ∑ r, b r*(v r : ℝ) := by
  classical
  intro X₁ β₁ I₂ X₂ β₂ π₂ ov
  let _ : X₂.Over (Spec (CommRingCat.of k)) := ov
  obtain ⟨hInt,hProj,hFact,hdim,hCart₁,hCart₂,hPair⟩ :=
    actual_original_finite_two_stage_real_intersection p hp q hq hDistinct
  let _ : IsIntegral X₂ := hInt
  let _ : X₂.IsProjectiveOver k := hProj
  let _ : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFact
  have hNoeth : IsNoetherian X₂ := isNoetherian_of_finiteType (X₂ ↘ Spec (.of k))
  let _ : IsNoetherian X₂ := hNoeth
  refine ⟨hInt,hProj,hFact,hdim,hNoeth,hCart₁,hCart₂,?_⟩
  intro noethX intX projX factX C c a b N hNef D F hF hFD d dM u uM v vM hD hM
  let B := (classIntersectionForm k hdim).baseChange ℝ
  let t := TensorProduct.mk ℤ ℝ (Additive (LineBundleClass X₂)) (1 : ℝ)
  let f : SchemeWeilDivisor X₂ →+ ℝ :=
    ((B N).toAddMonoidHom.comp t.toAddMonoidHom).comp c
  have hNative (E : SchemeWeilDivisor X₂) (hE : 0 ≤ E) : 0 ≤ f E :=
    actual_native_real_effective_weil_intersection_nonnegative k hdim N E hNef hE
  have hRead (E : SchemeWeilDivisor X₂) (d' : ℤ) (u' : ι → ℤ) (v' : ρ → ℤ)
      (hE : (c E).toMul = C d' u' v') :
      f E = (d' : ℝ) - (∑ i, a i*(u' i : ℝ)) - ∑ r, b r*(v' r : ℝ) := by
    have hE' : c E = Additive.ofMul (C d' u' v') := congrArg Additive.ofMul hE
    change B N ((1 : ℝ) ⊗ₜ[ℤ] c E) = _
    rw [hE']
    simpa only [one_mul] using hPair 1 a b d' u' v'
  have hFpos := hNative F hF
  have hMpos := hNative (D-F) (sub_nonneg.mpr hFD)
  have hSub : f (D-F) = f D - f F := map_sub f D F
  have hDread := hRead D d u v hD
  have hMread := hRead (D-F) dM uM vM hM
  rw [hMread] at hMpos
  refine ⟨hMpos,?_⟩
  rw [hMread,hDread] at hSub
  linarith only [hSub,hFpos]
end
end BiranII.OriginalFiniteTwoStageNativeMovingRealBounds
