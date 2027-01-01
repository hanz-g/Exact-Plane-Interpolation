import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial

/-! The literal branch substitution of Paper I §13.3: in the original
polynomial chart convention y is C X, z is X. The two normal arguments
become w and θ w². It extends to an actual localization only when its
denominator is a unit at the given point (a,a²). This leaf does not
assert that a particular native Rees chart has these coordinates. -/
noncomputable section
open scoped Polynomial
set_option autoImplicit false

namespace EPIPaperI.CobleWBranchSeries
universe u
variable (K : Type u) [Field K]

abbrev WChartRing := (K[X])[X]
abbrev BranchSeries := PowerSeries (K[X])

abbrev Y : WChartRing K := Polynomial.C Polynomial.X
abbrev Z : WChartRing K := Polynomial.X
abbrev branchParameter : BranchSeries K := PowerSeries.X
abbrev branchTheta : BranchSeries K := PowerSeries.C Polynomial.X
abbrev pointConst : K →+* BranchSeries K := PowerSeries.C.comp Polynomial.C

def branchY (a : K) : BranchSeries K := pointConst K a + branchParameter K

def branchZ (a : K) : BranchSeries K :=
  (branchY K a)^2 + branchTheta K * (branchParameter K)^2

def branchSeriesMap (a : K) : WChartRing K →+* BranchSeries K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (pointConst K) (branchY K a)) (branchZ K a)

def branchPointEval (a : K) : WChartRing K →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom a) (a^2)

theorem branchSeriesMap_Y (a : K) : branchSeriesMap K a (Y K) = branchY K a := by
  change (Polynomial.C Polynomial.X).eval₂ _ _ = _
  rw [Polynomial.eval₂_C]
  exact Polynomial.eval₂_X _ _

theorem branchSeriesMap_Z (a : K) : branchSeriesMap K a (Z K) = branchZ K a :=
  Polynomial.eval₂_X _ _

theorem branchSeriesMap_Y_sub (a : K) :
    branchSeriesMap K a (Y K - Polynomial.C (Polynomial.C a)) = branchParameter K := by
  rw [map_sub,branchSeriesMap_Y]
  have hc : branchSeriesMap K a (Polynomial.C (Polynomial.C a)) = pointConst K a := by
    change (Polynomial.C (Polynomial.C a)).eval₂ _ _ = _
    rw [Polynomial.eval₂_C]
    exact Polynomial.eval₂_C _ _
  rw [hc]
  exact add_sub_cancel_left _ _

theorem branchSeriesMap_Z_sub_square (a : K) :
    branchSeriesMap K a (Z K - (Y K)^2) = branchTheta K * (branchParameter K)^2 := by
  rw [map_sub,map_pow,branchSeriesMap_Z,branchSeriesMap_Y]
  exact add_sub_cancel_left _ _

private theorem branchY_constantCoeff (a : K) :
    PowerSeries.constantCoeff (branchY K a) = Polynomial.C a := by
  simp only [branchY,pointConst,RingHom.comp_apply,map_add,PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C,add_zero]

private theorem branchZ_constantCoeff (a : K) :
    PowerSeries.constantCoeff (branchZ K a) = Polynomial.C (a^2) := by
  simp only [branchZ,branchTheta,branchParameter,map_add,map_mul,map_pow,PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C,branchY_constantCoeff,zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero,add_zero]

theorem branchSeriesMap_constantCoeff (a : K) :
    (PowerSeries.constantCoeff (R := K[X])).comp (branchSeriesMap K a) =
      Polynomial.C.comp (branchPointEval K a) := by
  have hcoef : (PowerSeries.constantCoeff (R := K[X])).comp
      (Polynomial.eval₂RingHom (pointConst K) (branchY K a)) =
        Polynomial.C.comp (Polynomial.evalRingHom a) := by
    apply Polynomial.ringHom_ext
    · intro b
      change PowerSeries.constantCoeff ((Polynomial.C b).eval₂ (pointConst K) (branchY K a)) =
        Polynomial.C ((Polynomial.C b).eval a)
      rw [Polynomial.eval₂_C,Polynomial.eval_C]
      exact PowerSeries.constantCoeff_C _
    · change PowerSeries.constantCoeff (Polynomial.X.eval₂ (pointConst K) (branchY K a)) =
        Polynomial.C (Polynomial.X.eval a)
      rw [Polynomial.eval₂_X,Polynomial.eval_X,branchY_constantCoeff]
  apply Polynomial.ringHom_ext
  · intro b
    change PowerSeries.constantCoeff ((Polynomial.C b).eval₂
      (Polynomial.eval₂RingHom (pointConst K) (branchY K a)) (branchZ K a)) =
      Polynomial.C ((Polynomial.C b).eval₂ (Polynomial.evalRingHom a) (a^2))
    rw [Polynomial.eval₂_C,Polynomial.eval₂_C]
    exact RingHom.congr_fun hcoef b
  · change PowerSeries.constantCoeff (branchSeriesMap K a (Z K)) =
      Polynomial.C (Polynomial.X.eval₂ (Polynomial.evalRingHom a) (a^2))
    rw [branchSeriesMap_Z,Polynomial.eval₂_X,branchZ_constantCoeff]

theorem branchSeriesMap_denominator_isUnit (a : K) (d : WChartRing K)
    (hd : branchPointEval K a d ≠ 0) :
    IsUnit (branchSeriesMap K a d) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [show PowerSeries.constantCoeff (branchSeriesMap K a d) =
    Polynomial.C (branchPointEval K a d) from RingHom.congr_fun (branchSeriesMap_constantCoeff K a) d]
  exact (isUnit_iff_ne_zero.mpr hd).map Polynomial.C

def branchSeriesMap_on_away (a : K) (d : WChartRing K)
    (hd : branchPointEval K a d ≠ 0) : Localization.Away d →+* BranchSeries K :=
  IsLocalization.Away.lift d (branchSeriesMap_denominator_isUnit K a d hd)

theorem branchSeriesMap_on_away_eq (a : K) (d : WChartRing K)
    (hd : branchPointEval K a d ≠ 0) (p : WChartRing K) :
    branchSeriesMap_on_away K a d hd (algebraMap (WChartRing K) (Localization.Away d) p) =
      branchSeriesMap K a p :=
  IsLocalization.Away.lift_eq d (branchSeriesMap_denominator_isUnit K a d hd) p

end EPIPaperI.CobleWBranchSeries
