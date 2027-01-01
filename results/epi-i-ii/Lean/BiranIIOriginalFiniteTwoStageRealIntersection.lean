import BiranIIOriginalFiniteTwoStageSignedPicardIntersection
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.Analysis.Real.Sqrt

/-! Real weights in the actual Chow pairing of the original twice blown-up
surface. Every class uses the same actual Cartier ideals; the real
coordinates act in the tensor product of the actual Picard group. -/
namespace BiranII.OriginalFiniteTwoStageRealIntersection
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


def originalFiniteTwoStageRealClass
    (p : ι → k × k)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hCart₁ : ∀ i, (((originalPointX₀ (p i).1 (p i).2).ker).comap
      (originalFiniteProjectiveCenter p).blowupToBase).IsEffectiveCartier)
    (hCart₂ : ∀ r, ((q r).ker.comap
      (⨅ b, (q b).ker : (originalFiniteProjectiveCenter p).blowup.IdealSheafData).blowupToBase).IsEffectiveCartier)
    (d : ℝ) (nV : ι → ℝ) (nH : ρ → ℝ) :
    ℝ ⊗[ℤ] Additive (LineBundleClass (⨅ b, (q b).ker : (originalFiniteProjectiveCenter p).blowup.IdealSheafData).blowup) :=
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  let I₂ : (originalFiniteProjectiveCenter p).blowup.IdealSheafData := ⨅ b, (q b).ker
  let β₂ := I₂.blowupToBase
  (d ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.pullback (β₂ ≫ β₁) (originalPlaneHyperplaneClass k))) +
    (∑ i, nV i ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.pullback β₂ (mk (hCart₁ i).toInvertibleSheaf))) +
    ∑ r, nH r ⊗ₜ[ℤ] Additive.ofMul (mk (hCart₂ r).toInvertibleSheaf)

theorem actual_original_finite_two_stage_real_intersection [CharZero k]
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
      (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((q r).ker.comap β₂).IsEffectiveCartier),
      let _ : IsIntegral X₂ := hInt
      let _ : X₂.IsProjectiveOver k := hProj
      let _ : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFact
      let C := originalFiniteTwoStageSignedClass p q hCart₁ hCart₂
      let N := originalFiniteTwoStageRealClass p q hCart₁ hCart₂
      ∀ (d : ℝ) (a : ι → ℝ) (b : ρ → ℝ)
        (d' : ℤ) (a' : ι → ℤ) (b' : ρ → ℤ),
        ((classIntersectionForm k hdim).baseChange ℝ) (N d a b)
          ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul (C d' a' b')) =
        d*(d' : ℝ) - (∑ i, a i*(a' i : ℝ)) - ∑ r, b r*(b' r : ℝ) := by
  classical
  intro X₁ β₁ I₂ X₂ β₂ π₂ ov
  let _ : X₂.Over (Spec (CommRingCat.of k)) := ov
  have hGeom := actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct
  let hInt : IsIntegral X₂ := hGeom.1
  let hProj : X₂.IsProjectiveOver k :=
    actual_original_finite_second_marked_projectivity p q
  have hFD := actual_original_finite_second_marked_factorial_dimension p hp q hq hDistinct
  let hFact : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFD.1
  have hdim : topologicalKrullDim X₂ ≤ 2 := hFD.2.le
  let _ : IsIntegral X₂ := hInt
  let _ : X₂.IsProjectiveOver k := hProj
  let _ : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFact
  obtain ⟨hCart₁,hCart₂,hPair⟩ :=
    actual_original_finite_two_stage_signed_picard_intersection p hp q hq hDistinct
  refine ⟨hInt,hProj,hFact,hdim,hCart₁,hCart₂,?_⟩
  intro intX projX factX C N d a b d' a' b'
  let H : LineBundleClass X₂ := LineBundleClass.pullback (β₂ ≫ β₁) (originalPlaneHyperplaneClass k)
  let E (i : ι) : LineBundleClass X₂ := LineBundleClass.pullback β₂ (mk (hCart₁ i).toInvertibleSheaf)
  let F (r : ρ) : LineBundleClass X₂ := mk (hCart₂ r).toInvertibleSheaf
  let L : LineBundleClass X₂ := C d' a' b'
  let B := (classIntersectionForm k hdim).baseChange ℝ
  let W : ℝ ⊗[ℤ] Additive (LineBundleClass X₂) := (1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul L
  let f := B.flip W
  have hEval (r : ℝ) (M : LineBundleClass X₂) :
      f (r ⊗ₜ[ℤ] Additive.ofMul M) = r * (classIntersectionNumber k X₂ M L : ℝ) := by
    change (classIntersectionForm k hdim).baseChange ℝ
      (r ⊗ₜ[ℤ] Additive.ofMul M) ((1 : ℝ) ⊗ₜ[ℤ] Additive.ofMul L) = _
    rw [LinearMap.BilinForm.baseChange_tmul, classIntersectionForm_apply]
    simp only [mul_one,zsmul_eq_mul]
    exact mul_comm _ _
  have hH : C 1 (fun _ => 0) (fun _ => 0) = H := by
    change H ^ (1 : ℤ) * (∏ i, E i ^ (0 : ℤ)) * (∏ r, F r ^ (0 : ℤ)) = H
    simp
  have hE (i : ι) : C 0 (fun j => if j=i then 1 else 0) (fun _ => 0) = E i := by
    change H ^ (0 : ℤ) * (∏ j, E j ^ (if j=i then (1 : ℤ) else 0)) *
      (∏ r, F r ^ (0 : ℤ)) = E i
    have hProd : (∏ j, E j ^ (if j=i then (1 : ℤ) else 0)) = E i := by
      calc
        _ = ∏ j, (if j=i then E j else 1) := by
          apply Finset.prod_congr rfl
          intro j _
          split <;> simp_all
        _ = E i := Fintype.prod_ite_eq' i E
    simp only [zpow_zero,Finset.prod_const_one,one_mul,mul_one,hProd]
  have hF (r : ρ) : C 0 (fun _ => 0) (fun s => if s=r then 1 else 0) = F r := by
    change H ^ (0 : ℤ) * (∏ i, E i ^ (0 : ℤ)) *
      (∏ s, F s ^ (if s=r then (1 : ℤ) else 0)) = F r
    have hProd : (∏ s, F s ^ (if s=r then (1 : ℤ) else 0)) = F r := by
      calc
        _ = ∏ s, (if s=r then F s else 1) := by
          apply Finset.prod_congr rfl
          intro s _
          split <;> simp_all
        _ = F r := Fintype.prod_ite_eq' r F
    simp only [zpow_zero,Finset.prod_const_one,one_mul,hProd]
  have hH' : classIntersectionNumber k X₂ H L = d' := by
    have h := hPair 1 d' (fun _ => 0) a' (fun _ => 0) b'
    change classIntersectionNumber k X₂ (C 1 (fun _ => 0) (fun _ => 0)) L = _ at h
    rw [hH] at h
    simpa using h
  have hE' (i : ι) : classIntersectionNumber k X₂ (E i) L = -a' i := by
    have h := hPair 0 d' (fun j => if j=i then 1 else 0) a' (fun _ => 0) b'
    change classIntersectionNumber k X₂ (C 0 (fun j => if j=i then 1 else 0)
      (fun _ => 0)) L = _ at h
    rw [hE i] at h
    have hSum : (∑ j, (if j=i then (1 : ℤ) else 0) * a' j) = a' i := by
      simp [ite_mul]
    rw [hSum] at h
    simpa using h
  have hF' (r : ρ) : classIntersectionNumber k X₂ (F r) L = -b' r := by
    have h := hPair 0 d' (fun _ => 0) a' (fun s => if s=r then 1 else 0) b'
    change classIntersectionNumber k X₂ (C 0 (fun _ => 0)
      (fun s => if s=r then 1 else 0)) L = _ at h
    rw [hF r] at h
    have hSum : (∑ s, (if s=r then (1 : ℤ) else 0) * b' s) = b' r := by
      simp [ite_mul]
    rw [hSum] at h
    simpa using h
  change f ((d ⊗ₜ[ℤ] Additive.ofMul H) +
    (∑ i, a i ⊗ₜ[ℤ] Additive.ofMul (E i)) +
    ∑ r, b r ⊗ₜ[ℤ] Additive.ofMul (F r)) = _
  simp only [map_add,map_sum,hEval,hH',hE',hF',Int.cast_neg,mul_neg,
    Finset.sum_neg_distrib,sub_eq_add_neg]

end
end BiranII.OriginalFiniteTwoStageRealIntersection
