import BiranIIOriginalFiniteTwoStageSignedPicardIntersection
import BiranIIOriginalFiniteTwoStageTotalClassEulerFamily
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.EulerCharacteristic

/-! The native Euler linear form on the actual original twice-blown-up
plane, in its actual total-exceptional coordinates. This is the numerical
canonical-intersection quantity of the same moving line, not an assumed
Riemann–Roch model. Only nonnegative degree and total orders are needed
for the nef moving part. -/
namespace BiranII.OriginalFiniteTwoStageNativeEulerLinearForm
open AlgebraicGeometry CategoryTheory Scheme.Modules TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass
open TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open BiranII.OriginalFiniteSecondMarkedProjectivity
open BiranII.OriginalFiniteSecondMarkedFactorialDimension
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k] {ι : Type w} [Fintype ι] {ρ : Type z} [Fintype ρ]

theorem actual_original_finite_two_stage_native_euler_linear_form
    (p : ι → k × k) (hp : Function.Injective p)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k))) :
    let X₁ := (originalFiniteProjectiveCenter p).blowup
    let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
    let I₂ : X₁.IdealSheafData := ⨅ r, (q r).ker
    let X₂ := I₂.blowup
    let β₂ := I₂.blowupToBase
    let _ : X₂.Over (Spec (CommRingCat.of k)) := ⟨β₂ ≫ originalGlobalFirstGround p⟩
    ∃ (hInt : IsIntegral X₂) (hProj : X₂.IsProjectiveOver k)
      (hFact : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x))
      (hdim : topologicalKrullDim X₂ ≤ 2)
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((q r).ker.comap β₂).IsEffectiveCartier),
      let _ : IsIntegral X₂ := hInt
      let _ : X₂.IsProjectiveOver k := hProj
      let _ : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFact
      let C := originalFiniteTwoStageSignedClass p q hCart₁ hCart₂
      ∀ (d : ℕ) (a : ι → ℕ) (b : ρ → ℕ),
        eulerCharLinearForm k hdim (Additive.ofMul (C (d : ℤ) (fun i => (a i : ℤ)) (fun r => (b r : ℤ)))) =
          3 * (d : ℤ) - (∑ i, (a i : ℤ)) - ∑ r, (b r : ℤ) := by
  classical
  intro X₁ β₁ I₂ X₂ β₂ ov
  let _ : X₂.Over (Spec (CommRingCat.of k)) := ov
  have hGeom := actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct
  let hInt : IsIntegral X₂ := hGeom.1
  let hProj : X₂.IsProjectiveOver k := actual_original_finite_second_marked_projectivity p q
  have hFD := actual_original_finite_second_marked_factorial_dimension p hp q hq hDistinct
  let hFact : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFD.1
  have hdim : topologicalKrullDim X₂ ≤ 2 := hFD.2.le
  let _ : IsIntegral X₂ := hInt
  let _ : X₂.IsProjectiveOver k := hProj
  let _ : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFact
  obtain ⟨hCart₁,hCart₂,hPair⟩ :=
    actual_original_finite_two_stage_signed_picard_intersection p hp q hq hDistinct
  obtain ⟨_hc₁,_hc₂,hEuler⟩ :=
    actual_original_finite_two_stage_total_class_euler p hp q hq hDistinct
  refine ⟨hInt,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX projX factX C d a b
  let L : LineBundleClass X₂ := (C (d : ℤ) (fun i => (a i : ℤ)) (fun r => (b r : ℤ)))
  have hZero : 2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X₂) 3 = 2 := by
    have h := hEuler 0 (fun _ => 0) (fun _ => 0)
    simpa [originalFiniteTwoStageTotalClass] using h
  have hChi : 2 * LineBundleClass.eulerCharBelow k L 3 =
      ((d : ℤ)+2)*((d : ℤ)+1) -
        (∑ i, (a i : ℤ)*((a i : ℤ)+1)) -
        ∑ r, (b r : ℤ)*((b r : ℤ)+1) := hEuler d a b
  have hSq : classIntersectionNumber k X₂ L L =
      (d : ℤ)*(d : ℤ) - (∑ i, (a i : ℤ)*(a i : ℤ)) -
        ∑ r, (b r : ℤ)*(b r : ℤ) :=
    hPair (d : ℤ) (d : ℤ) (fun i => (a i : ℤ)) (fun i => (a i : ℤ))
      (fun r => (b r : ℤ)) (fun r => (b r : ℤ))
  have hRR := two_mul_eulerCharBelow k hdim L
  change eulerCharLinearForm k hdim (Additive.ofMul L) = _
  calc
    _ = 2 * LineBundleClass.eulerCharBelow k L 3 -
        2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X₂) 3 -
        classIntersectionNumber k X₂ L L := by omega
    _ = _ := by
      rw [hChi,hZero,hSq]
      simp only [mul_add,mul_one,Finset.sum_add_distrib]
      ring
end
end BiranII.OriginalFiniteTwoStageNativeEulerLinearForm
