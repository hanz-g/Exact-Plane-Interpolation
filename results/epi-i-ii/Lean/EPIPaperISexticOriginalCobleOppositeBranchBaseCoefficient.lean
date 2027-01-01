import EPIPaperICobleWBranchSeries

/-! Read the z-coefficient of the actual branch at z=a² by the
already strict whole bivariate branch's constant coefficient. -/
noncomputable section
namespace EPIPaperI.CobleWBranchSeries
open Polynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

theorem branch_base_coefficient_constant_at_square (a : K) (g : K[X]) :
    PowerSeries.constantCoeff (g.eval₂ (pointConst K) (branchZ K a)) =
      Polynomial.C (g.eval (a^2)) := by
  have hZ := RingHom.congr_fun (branchSeriesMap_constantCoeff K a) (Z K)
  change PowerSeries.constantCoeff (branchSeriesMap K a (Z K)) = Polynomial.C (branchPointEval K a (Z K)) at hZ
  have he : branchPointEval K a (Z K) = a^2 := Polynomial.eval₂_X _ _
  rw [branchSeriesMap_Z,he] at hZ
  have hMap :
      (PowerSeries.constantCoeff (R := K[X])).comp (Polynomial.eval₂RingHom (pointConst K) (branchZ K a)) =
        Polynomial.C.comp (Polynomial.evalRingHom (a^2)) := by
    apply Polynomial.ringHom_ext
    · intro b
      change PowerSeries.constantCoeff ((Polynomial.C b).eval₂ (pointConst K) (branchZ K a)) =
        Polynomial.C ((Polynomial.C b).eval (a^2))
      rw [Polynomial.eval₂_C,Polynomial.eval_C]
      exact PowerSeries.constantCoeff_C _
    · rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change PowerSeries.constantCoeff (branchZ K a) = Polynomial.C (Polynomial.X.eval (a^2))
      rw [Polynomial.eval_X]
      exact hZ
  exact RingHom.congr_fun hMap g

end EPIPaperI.CobleWBranchSeries
