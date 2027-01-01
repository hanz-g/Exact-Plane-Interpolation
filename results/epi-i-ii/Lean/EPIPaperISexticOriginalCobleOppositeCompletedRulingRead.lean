import EPIPaperISexticOriginalCobleOppositeRatFuncCompletion
import EPIPaperISexticOriginalCobleOppositeLocalEigenforms
import EPIPaperISexticOriginalCobleOppositeLocalBranchFactors
import EPICobleOppositeHomogeneousBaseChange

/-! The actual K(z) change of (13.5), completed at each literal marked
root, has the exact original two eigenvalues. No choice of a new
coefficient embedding or sign of the completed branch is made. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling
open EPI.CobleOppositeActualFormalSquareRoot MvPolynomial
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev completedOppositeRoot (i : ActualE0BranchIndex) :=
  formalRoot (originalCobleEulerAllBranchParameter K i)
abbrev completedOppositeZ (i : ActualE0BranchIndex) :=
  originalCobleOppositeCompletedRatMap K i (originalCobleOppositeZ K)
abbrev completedOppositeEven (i : ActualE0BranchIndex) :=
  originalCobleOppositeCompletedRatMap K i (originalCobleOppositeEvenFraction K)
abbrev completedOppositeOdd (i : ActualE0BranchIndex) :=
  originalCobleOppositeCompletedRatMap K i (originalCobleOppositeOddFraction K)
abbrev completedOppositeScale (i : ActualE0BranchIndex) (u₀ : ℤ) :=
  (originalCobleOppositeCompletedRatMap K i (originalCobleOppositeP2Fraction K))^(-u₀)
abbrev completedOppositePositive (i : ActualE0BranchIndex) :=
  cobleCompletionInto K ((originalCobleEulerAllBranchPolynomial K).eval₂ PowerSeries.C
    (completedOppositeRoot K i))
abbrev completedOppositeNegative (i : ActualE0BranchIndex) :=
  cobleCompletionInto K ((originalCobleEulerAllBranchPolynomial K).eval₂ PowerSeries.C
    (-completedOppositeRoot K i))

theorem original_completed_ruling_eigenvalues (i : ActualE0BranchIndex) :
    let ψ := cobleCompletionInto K (completedOppositeRoot K i)
    completedOppositeZ K i = ψ^2 ∧
    (completedOppositeNegative K i)^2 = completedOppositeEven K i-ψ*completedOppositeOdd K i ∧
    (completedOppositePositive K i)^2 = completedOppositeEven K i+ψ*completedOppositeOdd K i := by
  let ψ := completedOppositeRoot K i
  let z := originalCobleOppositeLocalZ K i
  let e := originalCobleOppositeEven K
  let o := originalCobleOppositeOdd K
  let P := originalCobleEulerAllBranchPolynomial K
  let f := cobleCompletionInto K
  have hψ : ψ^2 = z := (originalCobleOppositeLocalBranchFactors K i).1
  have hp : (P.eval₂ PowerSeries.C ψ)^2 =
      e.eval₂ PowerSeries.C z + ψ * o.eval₂ PowerSeries.C z := by
    have h := originalCobleOpposite_parity_aeval K ψ
    change (P.eval₂ PowerSeries.C ψ)^2 =
      e.eval₂ PowerSeries.C (ψ^2) + ψ * o.eval₂ PowerSeries.C (ψ^2) at h
    rw [hψ] at h
    exact h
  have hm : (P.eval₂ PowerSeries.C (-ψ))^2 =
      e.eval₂ PowerSeries.C z - ψ * o.eval₂ PowerSeries.C z := by
    have h := originalCobleOpposite_parity_aeval K (-ψ)
    change (P.eval₂ PowerSeries.C (-ψ))^2 =
      e.eval₂ PowerSeries.C ((-ψ)^2) + (-ψ) * o.eval₂ PowerSeries.C ((-ψ)^2) at h
    simpa only [neg_sq,hψ,neg_mul,sub_eq_add_neg] using h
  have he : completedOppositeEven K i = f (e.eval₂ PowerSeries.C z) :=
    cobleRatFuncToCompletion_polynomial K _ e
  have ho : completedOppositeOdd K i = f (o.eval₂ PowerSeries.C z) :=
    cobleRatFuncToCompletion_polynomial K _ o
  refine ⟨(original_coble_completed_ratio_z K i).trans
    ((congrArg f hψ.symm).trans (map_pow f ψ 2)), ?_, ?_⟩
  · rw [he,ho]
    simpa only [map_pow,map_sub,map_mul] using congrArg f hm
  · rw [he,ho]
    simpa only [map_pow,map_add,map_mul] using congrArg f hp

theorem original_opposite_Homogeneous_after_actual_completion
    (i : ActualE0BranchIndex) (h : ℕ) (u₀ : ℤ) (F : BinaryForm (RatFunc K) h) :
    let f := originalCobleOppositeCompletedRatMap K i
    let z := completedOppositeZ K i
    let a := completedOppositeEven K i
    let b := completedOppositeOdd K i
    MvPolynomial.map f (originalCobleOppositeFractionTransform K h u₀ F).val =
      C (completedOppositeScale K i u₀) * aeval (rulingRows a b (z*b) a) (MvPolynomial.map f F.val) := by
  dsimp only
  rw [originalCobleOppositeFractionTransform_literal,Algebra.smul_def,MvPolynomial.algebraMap_eq]
  let f := originalCobleOppositeCompletedRatMap K i
  let z := originalCobleOppositeZ K
  let a := originalCobleOppositeEvenFraction K
  let b := originalCobleOppositeOddFraction K
  let P := originalCobleOppositeP2Fraction K
  have hMap := literal_ruling_change_scalar_extension f a b (z*b) a (P^(-u₀)) F.val
  rw [map_mul f z b, map_zpow₀ f P (-u₀)] at hMap
  exact hMap

end EPIPaperISexticProj.E0AlgebraicSpecialization
