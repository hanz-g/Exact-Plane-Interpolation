import EPIActualReesDegreeOneNumeratorRatioReadback
import EPIActualReesMultiplicativeIndexSeparatorUnit
import EPIPaperISexticOriginalCobleDVRFirstSelectedExceptionalRadius
import EPIPaperISexticOriginalCobleDVRShiftedRadialMark

/-! The actual moving Coble marked chart: the two exact coordinate
differences are u*a₀ and u*a₁, with u the shifted radial polynomial
itself and a_j the literal homogeneous fraction with separator cancelled. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII EPIOneMarkedRees
open EPIPaperI.CriticalActualRelativeTenMarkCenter
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "p" => originalCobleDVRMarkedArc K v
local notation "J" => center p
local notation "Y" => originalCobleDVRFirstGlued K v
local notation "U" i:arg c:arg => originalCobleDVRShiftedRadialOpen K v i c

abbrev originalCobleDVRShiftedRadialChartIndex (i : Fin 10) (c : K) : actualReesIndex J :=
  originalCobleDVRSelectedRadiusIndex K v (originalCobleDVRShiftedRadialIndex K v i c)
    (separator p i) (original_coble_DVR_actual_separator_nonzero K v i)

def originalCobleDVRShiftedRadialSectionsIso (i : Fin 10) (c : K) :
    Γ(Y,(U i c).val) ≅ CommRingCat.of (actualReesChart J (originalCobleDVRShiftedRadialChartIndex K v i c)) := by
  let t := originalCobleDVRShiftedRadialIndex K v i c
  let s := separator p i
  let hs := original_coble_DVR_actual_separator_nonzero K v i
  let q := originalCobleDVRShiftedRadialChartIndex K v i c
  let j := originalCobleDVRFirstLeft K v
  let _ : IsOpenImmersion j := originalCobleDVRSelectedFirstLeft_openImmersion K v
  let T := nativeExceptionalPowerActualChartOpen J q
  have h : (U i c).val = j ''ᵁ T := original_coble_selected_radius_chart_open K v t s hs
  exact (eqToIso (congrArg (fun V : (Y).Opens => Γ(Y,V)) h)).trans
    ((j.appIso T).trans (nativeExceptionalPowerActualChartReadback J q))

abbrev originalCobleDVRShiftedRadialCoeff (i : Fin 10) (c : K) :
    Plane K →+* Γ(Y,(U i c).val) :=
  (originalCobleDVRShiftedRadialSectionsIso K v i c).inv.hom.comp
    (algebraMap (Plane K) (actualReesChart J (originalCobleDVRShiftedRadialChartIndex K v i c)))

abbrev originalCobleDVRShiftedRadialU (i : Fin 10) (c : K) : Γ(Y,(U i c).val) :=
  originalCobleDVRShiftedRadialCoeff K v i c (originalCobleDVRShiftedRadialPolynomial K v i c)

def originalCobleDVRShiftedRadialAxisRatio (i : Fin 10) (c : K) (b : Fin 2) : Γ(Y,(U i c).val) :=
  (originalCobleDVRShiftedRadialSectionsIso K v i c).inv (
    algebraMap (Plane K) (actualReesChart J (originalCobleDVRShiftedRadialChartIndex K v i c))
      (separator p i) *
    reesChartDegreeOneNumeratorRatio J (originalCobleDVRShiftedRadialChartIndex K v i c)
      (separator p i * axis p i b) (denominator_mem_center p i b))

theorem original_Coble_moving_radius_times_axis_ratio (i : Fin 10) (c : K) (b : Fin 2) :
    originalCobleDVRShiftedRadialU K v i c * originalCobleDVRShiftedRadialAxisRatio K v i c b =
      originalCobleDVRShiftedRadialCoeff K v i c (axis p i b) := by
  let t := originalCobleDVRShiftedRadialIndex K v i c
  let q := originalCobleDVRShiftedRadialChartIndex K v i c
  let s := separator p i
  let w := originalCobleDVRShiftedRadialPolynomial K v i c
  let ψ : Plane K →+* actualReesChart J q := algebraMap (Plane K) (actualReesChart J q)
  let r := reesChartDegreeOneNumeratorRatio J q (s * axis p i b) (denominator_mem_center p i b)
  let E := originalCobleDVRShiftedRadialSectionsIso K v i c
  have hq : q.val = s*t.val := rfl
  have hqt : q.val = s*(s*w) := rfl
  have hu : IsUnit (ψ s) := rees_chart_coefficient_factor_isUnit J q t s hq
  have hR : ψ q.val * r = ψ (s * axis p i b) :=
    rees_chart_denominator_times_numerator_ratio J q (s * axis p i b) (denominator_mem_center p i b)
  have h : ψ w * (ψ s * r) = ψ (axis p i b) := by
    apply hu.mul_left_cancel
    calc
      ψ s * (ψ w * (ψ s * r)) = ψ q.val * r := by
        simp only [hqt, map_mul]
        ac_rfl
      _ = ψ (s * axis p i b) := hR
      _ = ψ s * ψ (axis p i b) := map_mul ψ _ _
  change E.inv (ψ w) * E.inv (ψ s * r) = E.inv (ψ (axis p i b))
  exact (map_mul E.inv.hom _ _).symm.trans (congrArg E.inv.hom h)

theorem original_Coble_actual_moving_coordinate_readback (i : Fin 10) (c : K) (b : Fin 2) :
    originalCobleDVRShiftedRadialCoeff K v i c (MvPolynomial.X b) =
      originalCobleDVRShiftedRadialCoeff K v i c (MvPolynomial.C (markCoordinate (p i) b)) +
        originalCobleDVRShiftedRadialU K v i c * originalCobleDVRShiftedRadialAxisRatio K v i c b := by
  rw [original_Coble_moving_radius_times_axis_ratio, axis, map_sub]
  abel

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
