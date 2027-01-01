import BiranIIOriginalFiniteTwoStageInversePicardIntersection
import BiranIIOriginalFiniteSecondMarkedSmoothGeometry
import BiranIIOriginalFiniteSecondMarkedProjectivity
import BiranIIOriginalFiniteSecondMarkedFactorialDimension
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear

/-! The actual original integral projective twice marked plane, with the
same original rational near marks, now has a diagonal native intersection
pairing on all integer total-exceptional Picard coordinates. The inverse
Euler pairing is transported by official bilinearity, not a numerical model.
No assertion of effectivity or nefness is made. -/
namespace BiranII.OriginalFiniteTwoStageSignedPicardIntersection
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
open BiranII.OriginalFiniteSecondMarkedSmoothGeometry
open BiranII.OriginalFiniteSecondMarkedProjectivity
open BiranII.OriginalFiniteSecondMarkedFactorialDimension
open TauCeti.AlgebraicGeometry.Chow

private def rosterClass {G : Type*} [CommGroup G] (H : G) (E : ι → G) (F : ρ → G)
    (d : ℤ) (a : ι → ℤ) (b : ρ → ℤ) : G :=
  H ^ d * (∏ i, E i ^ a i) * ∏ j, F j ^ b j

private theorem rosterClass_add {G : Type*} [CommGroup G] (H : G) (E : ι → G) (F : ρ → G)
    (d d' : ℤ) (a a' : ι → ℤ) (b b' : ρ → ℤ) :
    rosterClass H E F (d+d') (fun i => a i+a' i) (fun j => b j+b' j) =
      rosterClass H E F d a b * rosterClass H E F d' a' b' := by
  simp only [rosterClass,zpow_add,Finset.prod_mul_distrib]
  ac_rfl

private theorem rosterClass_pos_neg {G : Type*} [CommGroup G]
    (H : G) (E : ι → G) (F : ρ → G) (d : ℤ) (a : ι → ℤ) (b : ρ → ℤ) :
    rosterClass H E F d a b =
      rosterClass H E F (d.toNat : ℤ) (fun i => ((a i).toNat : ℤ))
        (fun j => ((b j).toNat : ℤ)) *
      (rosterClass H E F ((-d).toNat : ℤ) (fun i => ((-a i).toNat : ℤ))
        (fun j => ((-b j).toNat : ℤ)))⁻¹ := by
  have hd : d + ((-d).toNat : ℤ) = (d.toNat : ℤ) := by omega
  have ha : (fun i => a i + ((-a i).toNat : ℤ)) =
      (fun i => ((a i).toNat : ℤ)) := by
    funext i
    omega
  have hb : (fun j => b j + ((-b j).toNat : ℤ)) =
      (fun j => ((b j).toNat : ℤ)) := by
    funext j
    omega
  have h := rosterClass_add H E F d ((-d).toNat : ℤ) a
    (fun i => ((-a i).toNat : ℤ)) b (fun j => ((-b j).toNat : ℤ))
  rw [hd,ha,hb] at h
  rw [h]
  simp [mul_assoc]

private theorem signedSum_product {η : Type*} [Fintype η] (a b : η → ℤ) :
    (∑ i, a i * b i) =
      (∑ i, ((a i).toNat : ℤ)*((b i).toNat : ℤ)) -
      (∑ i, ((a i).toNat : ℤ)*((-b i).toNat : ℤ)) -
      (∑ i, ((-a i).toNat : ℤ)*((b i).toNat : ℤ)) +
      (∑ i, ((-a i).toNat : ℤ)*((-b i).toNat : ℤ)) := by
  calc
    _ = ∑ i, (((a i).toNat : ℤ)-((-a i).toNat : ℤ)) *
        (((b i).toNat : ℤ)-((-b i).toNat : ℤ)) := by
      apply Finset.sum_congr rfl
      intro i _
      have ha : ((a i).toNat : ℤ)-((-a i).toNat : ℤ) = a i := by omega
      have hb : ((b i).toNat : ℤ)-((-b i).toNat : ℤ) = b i := by omega
      rw [ha,hb]
    _ = _ := by
      simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
      ring

/-- This private group calculation isolates the signed extension of the
verified nonnegative pairing. It does not supply any geometric premise. -/
private theorem rosterPair_signed {G : Type*} [CommGroup G]
    (H : G) (E : ι → G) (F : ρ → G) (P : G → G → ℤ)
    (hmL : ∀ x y z, P (x*y) z = P x z + P y z)
    (hmR : ∀ x y z, P x (y*z) = P x y + P x z)
    (hiL : ∀ x y, P x⁻¹ y = -P x y)
    (hiR : ∀ x y, P x y⁻¹ = -P x y)
    (hPos : ∀ (d d' : ℕ) (a a' : ι → ℕ) (b b' : ρ → ℕ),
      P (rosterClass H E F (d : ℤ) (fun i => (a i : ℤ)) (fun j => (b j : ℤ)))
        (rosterClass H E F (d' : ℤ) (fun i => (a' i : ℤ)) (fun j => (b' j : ℤ))) =
          (d : ℤ)*(d' : ℤ) -
            (∑ i, (a i : ℤ)*(a' i : ℤ)) - ∑ j, (b j : ℤ)*(b' j : ℤ))
    (d d' : ℤ) (a a' : ι → ℤ) (b b' : ρ → ℤ) :
      P (rosterClass H E F d a b) (rosterClass H E F d' a' b') =
        d*d' - (∑ i, a i*a' i) - ∑ j, b j*b' j := by
  -- Transport each factor through its positive and negative integral parts.
  calc
    _ = P
        (rosterClass H E F (d.toNat : ℤ) (fun i => ((a i).toNat : ℤ))
          (fun j => ((b j).toNat : ℤ)) *
          (rosterClass H E F ((-d).toNat : ℤ) (fun i => ((-a i).toNat : ℤ))
            (fun j => ((-b j).toNat : ℤ)))⁻¹)
        (rosterClass H E F (d'.toNat : ℤ) (fun i => ((a' i).toNat : ℤ))
          (fun j => ((b' j).toNat : ℤ)) *
          (rosterClass H E F ((-d').toNat : ℤ) (fun i => ((-a' i).toNat : ℤ))
            (fun j => ((-b' j).toNat : ℤ)))⁻¹) :=
      congrArg₂ P (rosterClass_pos_neg H E F d a b) (rosterClass_pos_neg H E F d' a' b')
    _ = _ := by
      -- Expand exactly the four pairings of verified nonnegative classes.
      simp only [hmL,hmR,hiL,hiR]
      have hPP := hPos d.toNat d'.toNat (fun i => (a i).toNat)
        (fun i => (a' i).toNat) (fun j => (b j).toNat) (fun j => (b' j).toNat)
      have hPN := hPos d.toNat (-d').toNat (fun i => (a i).toNat)
        (fun i => (-a' i).toNat) (fun j => (b j).toNat) (fun j => (-b' j).toNat)
      have hNP := hPos (-d).toNat d'.toNat (fun i => (-a i).toNat)
        (fun i => (a' i).toNat) (fun j => (-b j).toNat) (fun j => (b' j).toNat)
      have hNN := hPos (-d).toNat (-d').toNat (fun i => (-a i).toNat)
        (fun i => (-a' i).toNat) (fun j => (-b j).toNat) (fun j => (-b' j).toNat)
      rw [hPP,hPN,hNP,hNN,signedSum_product a a',signedSum_product b b']
      have hd : (d.toNat : ℤ)-((-d).toNat : ℤ) = d := by omega
      have hd' : (d'.toNat : ℤ)-((-d').toNat : ℤ) = d' := by omega
      have hscalar : (d.toNat : ℤ)*(d'.toNat : ℤ) -
          (d.toNat : ℤ)*((-d').toNat : ℤ) -
          ((-d).toNat : ℤ)*(d'.toNat : ℤ) +
          ((-d).toNat : ℤ)*((-d').toNat : ℤ) = d*d' := by
        calc
          _ = ((d.toNat : ℤ)-((-d).toNat : ℤ)) *
              ((d'.toNat : ℤ)-((-d').toNat : ℤ)) := by ring
          _ = d*d' := congrArg₂ (fun x y : ℤ => x*y) hd hd'
      linear_combination hscalar

def originalFiniteTwoStageSignedClass
    (p : ι → k × k)
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hCart₁ : ∀ i, (((originalPointX₀ (p i).1 (p i).2).ker).comap
      (originalFiniteProjectiveCenter p).blowupToBase).IsEffectiveCartier)
    (hCart₂ : ∀ r, ((q r).ker.comap
      (⨅ b, (q b).ker : (originalFiniteProjectiveCenter p).blowup.IdealSheafData).blowupToBase).IsEffectiveCartier)
    (d : ℤ) (nV : ι → ℤ) (nH : ρ → ℤ) :
    LineBundleClass (⨅ b, (q b).ker : (originalFiniteProjectiveCenter p).blowup.IdealSheafData).blowup :=
  let β₁ := (originalFiniteProjectiveCenter p).blowupToBase
  let I₂ : (originalFiniteProjectiveCenter p).blowup.IdealSheafData := ⨅ b, (q b).ker
  let β₂ := I₂.blowupToBase
  LineBundleClass.pullback (β₂ ≫ β₁) (originalPlaneHyperplaneClass k) ^ d *
    (∏ i, LineBundleClass.pullback β₂ (mk (hCart₁ i).toInvertibleSheaf) ^ nV i) *
    (∏ r, mk (hCart₂ r).toInvertibleSheaf ^ nH r)

theorem actual_original_finite_two_stage_signed_picard_intersection [CharZero k]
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
      ∀ (d d' : ℤ) (nV nV' : ι → ℤ) (nH nH' : ρ → ℤ),
        classIntersectionNumber k X₂ (C d nV nH) (C d' nV' nH') =
          d*d' - (∑ i, nV i*nV' i) - ∑ r, nH r*nH' r := by
  classical
  intro X₁ β₁ I₂ X₂ β₂ ov
  let _ : X₂.Over (Spec (CommRingCat.of k)) := ov
  have hGeometry := actual_original_finite_second_marked_smooth_geometry p hp q hq hDistinct
  let _ : IsIntegral X₂ := hGeometry.1
  let _ : X₂.IsProjectiveOver k := actual_original_finite_second_marked_projectivity p q
  have hFD := actual_original_finite_second_marked_factorial_dimension p hp q hq hDistinct
  let _ : ∀ x : X₂, UniqueFactorizationMonoid (X₂.presheaf.stalk x) := hFD.1
  have hdim : topologicalKrullDim X₂ ≤ 2 := hFD.2.le
  obtain ⟨hCart₁,hCart₂,hInv⟩ :=
    actual_original_finite_two_stage_inverse_picard_intersection p hp q hq hDistinct
  refine ⟨hCart₁,hCart₂,?_⟩
  intro C d d' nV nV' nH nH'
  let H : LineBundleClass X₂ := LineBundleClass.pullback (β₂ ≫ β₁) (originalPlaneHyperplaneClass k)
  let E (i : ι) : LineBundleClass X₂ := LineBundleClass.pullback β₂ (mk (hCart₁ i).toInvertibleSheaf)
  let F (r : ρ) : LineBundleClass X₂ := mk (hCart₂ r).toInvertibleSheaf
  let P : LineBundleClass X₂ → LineBundleClass X₂ → ℤ := classIntersectionNumber k X₂
  have hPos (d d' : ℕ) (a a' : ι → ℕ) (b b' : ρ → ℕ) :
      P (rosterClass H E F (d : ℤ) (fun i => (a i : ℤ)) (fun j => (b j : ℤ)))
        (rosterClass H E F (d' : ℤ) (fun i => (a' i : ℤ)) (fun j => (b' j : ℤ))) =
          (d : ℤ)*(d' : ℤ) -
            (∑ i, (a i : ℤ)*(a' i : ℤ)) - ∑ j, (b j : ℤ)*(b' j : ℤ) := by
    let C₁ := originalFiniteTwoStageTotalClass p q hCart₁ hCart₂ d a b
    let C₂ := originalFiniteTwoStageTotalClass p q hCart₁ hCart₂ d' a' b'
    change classIntersectionNumber k X₂ C₁ C₂ = _
    exact (classIntersectionNumber_inv_inv k (X := X₂) hdim C₁ C₂).symm.trans
      (hInv d d' a a' b b')
  change P (rosterClass H E F d nV nH) (rosterClass H E F d' nV' nH') = _
  exact rosterPair_signed H E F P
    (classIntersectionNumber_mul_left k hdim) (classIntersectionNumber_mul_right k hdim)
    (classIntersectionNumber_inv_left k hdim) (classIntersectionNumber_inv_right k hdim)
    hPos d d' nV nV' nH nH'

end
end BiranII.OriginalFiniteTwoStageSignedPicardIntersection
