import BiranIIOriginalFiniteTwoStageTotalClassEulerFamily
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic

/-! Native surface intersection on the same actual original two marked
blowups. The two input Picard classes are inverses of the classes with
nonnegative degrees and nonnegative total proper/near weights.
Four genuine class Euler characteristics give the actual
diagonal intersection pairing. This does not assume or prove nefness. -/
namespace BiranII.OriginalFiniteTwoStageInversePicardIntersection
open AlgebraicGeometry CategoryTheory Scheme.Modules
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
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {ρ : Type z} [Fintype ρ]

private theorem weightSum_add {η : Type*} [Fintype η] (a b : η → ℕ) :
    (∑ i, ((a i+b i : ℕ) : ℤ)*(((a i+b i : ℕ) : ℤ)+1)) =
      (∑ i, (a i : ℤ)*((a i : ℤ)+1)) +
      (∑ i, (b i : ℤ)*((b i : ℤ)+1)) +
      2*(∑ i, (a i : ℤ)*(b i : ℤ)) := by
  calc
    _ = ∑ i, ((a i : ℤ)*((a i : ℤ)+1) + (b i : ℤ)*((b i : ℤ)+1) +
        2*((a i : ℤ)*(b i : ℤ))) := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]

theorem actual_original_finite_two_stage_inverse_picard_intersection [CharZero k]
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
    ∃ (hCart₁ : ∀ i, ((originalPointX₀ (p i).1 (p i).2).ker.comap β₁).IsEffectiveCartier)
      (hCart₂ : ∀ r, ((q r).ker.comap β₂).IsEffectiveCartier),
      let C := originalFiniteTwoStageTotalClass p q hCart₁ hCart₂
      ∀ (d d' : ℕ) (nV nV' : ι → ℕ) (nH nH' : ρ → ℕ),
        TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber k X₂
            (C d nV nH)⁻¹ (C d' nV' nH')⁻¹ =
          (d : ℤ)*(d' : ℤ) -
            (∑ i, (nV i : ℤ)*(nV' i : ℤ)) -
            ∑ r, (nH r : ℤ)*(nH' r : ℤ) := by
  classical
  intro X₁ β₁ I₂ X₂ β₂ ov
  let _ : X₂.Over (Spec (CommRingCat.of k)) := ov
  obtain ⟨hCart₁,hCart₂,hχ⟩ := actual_original_finite_two_stage_total_class_euler p hp
    q hq hDistinct
  refine ⟨hCart₁,hCart₂,?_⟩
  intro C d d' nV nV' nH nH'
  have hχ' (e : ℕ) (a : ι → ℕ) (b : ρ → ℕ) :
      2 * LineBundleClass.eulerCharBelow k (C e a b) 3 =
        ((e : ℤ)+2)*((e : ℤ)+1) -
          (∑ i, (a i : ℤ)*((a i : ℤ)+1)) -
          ∑ r, (b r : ℤ)*((b r : ℤ)+1) :=
    hχ e a b
  have hZero : C 0 (fun _ => 0) (fun _ => 0) = 1 := by
    simp only [C,originalFiniteTwoStageTotalClass,Nat.cast_zero,zpow_zero,
      Finset.prod_const_one,mul_one]
  have hMul :
      C (d+d') (fun i => nV i+nV' i) (fun r => nH r+nH' r) =
        C d nV nH * C d' nV' nH' := by
    dsimp only [C,originalFiniteTwoStageTotalClass]
    simp only [Nat.cast_add,zpow_add,Finset.prod_mul_distrib]
    ac_rfl
  have h0 : 2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass X₂) 3 = 2 := by
    have h := hχ' 0 (fun _ => 0) (fun _ => 0)
    rw [hZero] at h
    simpa using h
  have h1 := hχ' d nV nH
  have h2 := hχ' d' nV' nH'
  have hSum := hχ' (d+d') (fun i => nV i+nV' i) (fun r => nH r+nH' r)
  rw [weightSum_add nV nV',weightSum_add nH nH'] at hSum
  push_cast at hSum
  simp only [TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_eq,inv_inv]
  rw [← hMul]
  nlinarith [h0,h1,h2,hSum]

end
end BiranII.OriginalFiniteTwoStageInversePicardIntersection
