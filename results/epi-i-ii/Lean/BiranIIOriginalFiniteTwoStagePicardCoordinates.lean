import BiranIIOriginalFiniteTwoStageSignedPicardIntersection
import BiranIIOriginalFiniteTwoStagePicardGeneration
import BiranIIOriginalPlaneActualPicardGenerator

/-! Actual Picard generation and actual intersection pairing now give
unique integral coordinates of every class on the original same
twice marked plane. The coordinates are the actual total proper and
near Cartier line bundles, not a numerical lattice assumed isomorphic
to Picard. This is the necessary geometry before addressing signs of
prime classes and actual nefness. -/
namespace BiranII.OriginalFiniteTwoStagePicardCoordinates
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
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
attribute [local instance] MvPolynomial.gradedAlgebra

open BiranII.OriginalFiniteTwoStageTotalClassEulerFamily
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι] {ρ : Type z} [Fintype ρ]


open BiranII.OriginalFiniteTwoStageInversePicardIntersection
open TauCeti.AlgebraicGeometry.Chow


open BiranII.OriginalFiniteTwoStageSignedPicardIntersection
open BiranII.OriginalFiniteTwoStagePicardGeneration
open BiranII.OriginalPlaneActualPicardGenerator
open TauCeti.AlgebraicGeometry.Chow

theorem actual_original_finite_two_stage_picard_coordinates [CharZero k]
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
      let C := originalFiniteTwoStageSignedClass p q hCart₁ hCart₂
      Function.Bijective (fun z : ℤ × (ι → ℤ) × (ρ → ℤ) => C z.1 z.2.1 z.2.2) ∧
      (∀ (d d' : ℤ) (nV nV' : ι → ℤ) (nH nH' : ρ → ℤ),
        classIntersectionNumber k X₂ (C d nV nH) (C d' nV' nH') =
          d*d' - (∑ i, nV i*nV' i) - ∑ r, nH r*nH' r) := by
  classical
  intro X₁ β₁ I₂ X₂ β₂ ov
  let _ : X₂.Over (Spec (CommRingCat.of k)) := ov
  obtain ⟨hCart₁,hCart₂,hPair⟩ :=
    actual_original_finite_two_stage_signed_picard_intersection p hp q hq hDistinct
  refine ⟨hCart₁,hCart₂,?_⟩
  intro C
  have hPair' (d d' : ℤ) (a a' : ι → ℤ) (b b' : ρ → ℤ) :
      classIntersectionNumber k X₂ (C d a b) (C d' a' b') =
        d*d' - (∑ i, a i*a' i) - ∑ r, b r*b' r := hPair d d' a a' b b'
  refine ⟨⟨?_,?_⟩,hPair'⟩
  · rintro ⟨d,a,b⟩ ⟨d',a',b'⟩ h
    change C d a b = C d' a' b' at h
    have hd : d = d' := by
      have h₀ := congrArg (fun z : LineBundleClass X₂ =>
        classIntersectionNumber k X₂ z (C 1 (fun _ => 0) (fun _ => 0))) h
      rw [hPair' d 1 a (fun _ => 0) b (fun _ => 0),
        hPair' d' 1 a' (fun _ => 0) b' (fun _ => 0)] at h₀
      simpa only [mul_one,mul_zero,Finset.sum_const_zero,sub_zero] using h₀
    have ha (i : ι) : a i = a' i := by
      let v (j : ι) : ℤ := if j = i then 1 else 0
      have hv (w : ι → ℤ) : (∑ j, w j*v j) = w i := by
        change (∑ j, w j*(if j=i then 1 else 0)) = w i
        simp [mul_ite]
      have h₀ := congrArg (fun z : LineBundleClass X₂ =>
        classIntersectionNumber k X₂ z (C 0 v (fun _ => 0))) h
      rw [hPair' d 0 a v b (fun _ => 0),hPair' d' 0 a' v b' (fun _ => 0),
        hv a,hv a'] at h₀
      simpa only [mul_zero,Finset.sum_const_zero,sub_zero,zero_sub,neg_inj] using h₀
    have hb (r : ρ) : b r = b' r := by
      let v (j : ρ) : ℤ := if j = r then 1 else 0
      have hv (w : ρ → ℤ) : (∑ j, w j*v j) = w r := by
        change (∑ j, w j*(if j=r then 1 else 0)) = w r
        simp [mul_ite]
      have h₀ := congrArg (fun z : LineBundleClass X₂ =>
        classIntersectionNumber k X₂ z (C 0 (fun _ => 0) v)) h
      rw [hPair' d 0 a (fun _ => 0) b v,hPair' d' 0 a' (fun _ => 0) b' v,
        hv b,hv b'] at h₀
      simpa only [mul_zero,Finset.sum_const_zero,sub_zero,zero_sub,neg_inj] using h₀
    exact Prod.ext hd (Prod.ext (funext ha) (funext hb))
  · intro A
    obtain ⟨_hC₁,_hC₂,hGen⟩ :=
      actual_original_finite_two_stage_picard_generation p hp q hq hDistinct
    obtain ⟨B,nV,nH,hB⟩ := hGen A
    obtain ⟨_hD,_hInt,_hH,hPlane⟩ := actual_original_plane_picard_generator k
    obtain ⟨d,hd⟩ := hPlane B
    have hd' : B = originalPlaneHyperplaneClass k ^ d := hd
    refine ⟨(d,nV,nH),?_⟩
    change C d nV nH = A
    have hA : A = LineBundleClass.pullback (β₂ ≫ β₁) B *
        (∏ i, LineBundleClass.pullback β₂ (mk (hCart₁ i).toInvertibleSheaf) ^ nV i) *
        (∏ r, mk (hCart₂ r).toInvertibleSheaf ^ nH r) := hB
    rw [hd',LineBundleClass.pullback_zpow] at hA
    exact hA.symm

end
end BiranII.OriginalFiniteTwoStagePicardCoordinates
