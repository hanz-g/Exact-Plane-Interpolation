import EPIPaperIActualPlaneChartZeroReverse
import EPIPaperIActualPlaneChartZeroFractionNormalization

/-! The original homogeneous polynomial comparison in the actual ordinary
localization at X₀, before making the second inverse or any scheme arrow. -/
open HomogeneousLocalization

namespace EPIPaperI.ActualPlaneChartZero.LocalizationRescale

open EPIPaperI.ActualPlaneChartZero.Reverse
open EPIPaperI.ActualPlaneChartZero.FractionNormalization

noncomputable section
universe u
variable (K : Type u) [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev scalarMap := algebraMap K (locRing K)
private abbrev sourceMap := algebraMap (Poly₃ K) (locRing K)
private abbrev chartMap := algebraMap (chartRing K) (locRing K)

private def actualVars (i : Fin 3) : locRing K := sourceMap K (MvPolynomial.X i)
private def normalizedVars : Fin 3 → locRing K :=
  Fin.cases 1 (fun i : Fin 2 => chartMap K (coordinateRatio K i))

private theorem scale_normalizedVars :
    sourceMap K (x₀ K) • normalizedVars K = actualVars K := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change sourceMap K (x₀ K) * (1 : locRing K) = sourceMap K (x₀ K)
    exact mul_one _
  · change sourceMap K (x₀ K) * (coordinateRatio K i).val =
      sourceMap K (MvPolynomial.X i.succ)
    exact (mul_comm _ _).trans (coordinateRatio_clear_X₀ K i)

private theorem eval₂Hom_actualVars :
    MvPolynomial.eval₂Hom (scalarMap K) (actualVars K) = sourceMap K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have hCoeff : scalarMap K a = sourceMap K (MvPolynomial.C a) :=
      IsScalarTower.algebraMap_apply K (Poly₃ K) (locRing K) a
    exact (MvPolynomial.eval₂Hom_C _ _ a).trans hCoeff
  · intro i
    exact MvPolynomial.eval₂Hom_X' _ _ i

private theorem normalizedVals_read (j : Fin 3) :
    chartMap K (toChart K (coordinateEvaluation K (MvPolynomial.X j))) =
      normalizedVars K j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · have hEval : coordinateEvaluation K (MvPolynomial.X (0 : Fin 3)) = 1 := by
      simp only [coordinateEvaluation, MvPolynomial.eval₂Hom_X', Fin.cases_zero]
    have hChart : toChart K (coordinateEvaluation K (MvPolynomial.X (0 : Fin 3))) = 1 :=
      (congrArg (fun F : Poly₂ K => toChart K F) hEval).trans (map_one (toChart K))
    change chartMap K (toChart K (coordinateEvaluation K (MvPolynomial.X (0 : Fin 3)))) = 1
    exact (congrArg (fun z : chartRing K => chartMap K z) hChart).trans (map_one (chartMap K))
  · have hEval : coordinateEvaluation K (MvPolynomial.X i.succ) = MvPolynomial.X i := by
      simp only [coordinateEvaluation, MvPolynomial.eval₂Hom_X', Fin.cases_succ]
    have hChart : toChart K (coordinateEvaluation K (MvPolynomial.X i.succ)) =
        coordinateRatio K i :=
      (congrArg (fun F : Poly₂ K => toChart K F) hEval).trans (toChart_X K i)
    change chartMap K (toChart K (coordinateEvaluation K (MvPolynomial.X i.succ))) =
      chartMap K (coordinateRatio K i)
    exact congrArg (fun z : chartRing K => chartMap K z) hChart

private theorem eval₂Hom_normalizedVars :
    MvPolynomial.eval₂Hom (scalarMap K) (normalizedVars K) =
      (chartMap K).comp ((toChart K).comp (coordinateEvaluation K)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have hEval : coordinateEvaluation K (MvPolynomial.C a : Poly₃ K) =
        (MvPolynomial.C a : Poly₂ K) := MvPolynomial.eval₂Hom_C _ _ a
    have hChart : toChart K (coordinateEvaluation K (MvPolynomial.C a : Poly₃ K)) =
        algebraMap K (chartRing K) a :=
      (congrArg (fun F : Poly₂ K => toChart K F) hEval).trans (toChart_C K a)
    have hRead : chartMap K (toChart K (coordinateEvaluation K (MvPolynomial.C a : Poly₃ K))) =
        scalarMap K a :=
      (congrArg (fun z : chartRing K => chartMap K z) hChart).trans
        (IsScalarTower.algebraMap_apply K (chartRing K) (locRing K) a).symm
    exact (MvPolynomial.eval₂Hom_C _ _ a).trans hRead.symm
  · intro j
    exact (MvPolynomial.eval₂Hom_X' _ _ j).trans (normalizedVals_read K j).symm

/-- Normalize the original homogeneous polynomial using the actual original
coordinate fractions. The identity is in Localization.Away X₀ itself. -/
theorem original_homogeneous_image_rescale (d : ℕ)
    (F : Poly₃ K) (hF : F ∈ grade K d) :
    algebraMap (Poly₃ K) (locRing K) F =
      (algebraMap (Poly₃ K) (locRing K) (x₀ K)) ^ d *
        (toChart K (coordinateEvaluation K F)).val := by
  let q : locRing K := sourceMap K (x₀ K)
  let f : K →+* locRing K := scalarMap K
  have hOrd : F.eval₂ f (actualVars K) = sourceMap K F :=
    DFunLike.congr_fun (eval₂Hom_actualVars K) F
  have hNormalized : F.eval₂ f (normalizedVars K) = (toChart K (coordinateEvaluation K F)).val :=
    DFunLike.congr_fun (eval₂Hom_normalizedVars K) F
  have hGrade : F.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d F).1 hF
  have hGradeMapped : (MvPolynomial.map f F).IsHomogeneous d := hGrade.map f
  have hScale : F.eval₂ f (q • normalizedVars K) =
      q ^ d * F.eval₂ f (normalizedVars K) :=
    (MvPolynomial.eval_map f (q • normalizedVars K) F).symm.trans
      ((hGradeMapped.eval_smul q (normalizedVars K)).trans
        (congrArg (fun v : locRing K => q ^ d * v) (MvPolynomial.eval_map f (normalizedVars K) F)))
  have hScaledRead : F.eval₂ f (q • normalizedVars K) = sourceMap K F :=
    (congrArg (fun p : Fin 3 → locRing K => F.eval₂ f p) (scale_normalizedVars K)).trans hOrd
  exact hScaledRead.symm.trans
    (hScale.trans (congrArg (fun v : locRing K => q ^ d * v) hNormalized))

end
end EPIPaperI.ActualPlaneChartZero.LocalizationRescale
