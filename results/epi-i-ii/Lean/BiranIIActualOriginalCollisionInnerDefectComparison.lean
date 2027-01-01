import BiranIIActualOriginalInnerGamma
import BiranIIDefectCosts

/-! For the original one-sided path comparison against B(k), the same
native inner upper H1 is exact and polynomial lower kernel is at most
actual lower H0. At k=0 the polynomial lower kernel is zero, so no
negative-degree vanishing theorem is required. -/
namespace BiranII.NativeOriginalCollisionInnerDefectComparison
open BiranII.OriginalInnerCriticalRanks BiranII.OriginalInnerArbitraryDefects
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFiniteFirstOrdinaryEuler
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open Module LinearMap
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_collision_inner_defect_comparison
    {k : Type u} [Field k] [CharZero k] {I : Type w} [Fintype I]
    (p : I → k × k) (hp : Function.Injective p) (n : I → ℕ) (d : ℕ) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
    let β := finrank k Γ(originalFiniteProjectiveWeightedLine p n ((d : ℤ)-1),⊤)
    let γ := finrank k (Cohomology (originalFiniteProjectiveWeightedLine p n (d : ℤ)) 1)
    planeDim n p d ≤ β ∧
      (innerSize (layerAt n p) d : ℤ) =
        (jetLength n : ℤ) - tri d + planeDim n p d - γ := by
  classical
  intro Y overY β γ
  let _ : Y.Over (Spec (.of k)) := overY
  have hBeta : planeDim n p d ≤ β := by
    by_cases hd : d = 0
    · have h := previous_size n p d
      rw [hd] at h
      have h0 : finrank k (previous (layerAt n p) 0) + planeDim n p 0 = 0 := h
      have hz : planeDim n p 0 = 0 := by omega
      rw [hd,hz]
      exact Nat.zero_le _
    · have hpos : 0 < d := Nat.pos_of_ne_zero hd
      have h := actual_original_inner_hZero_jet_kernel p hp n (d-1)
      have hCast : ((d-1 : ℕ) : ℤ) = (d : ℤ)-1 := by omega
      rw [hCast,Nat.sub_add_cancel hpos] at h
      exact h.ge
  have hγ : γ = finrank k (Targets k n ⧸ range (atSites n p (d+1))) :=
    actual_original_inner_gamma p hp n d
  have hQ := (range (atSites n p (d+1))).finrank_quotient_add_finrank
  rw [target_dimension,← hγ,← previous_sites n p (d+1)] at hQ
  have hB : bubbleExcess n p d = γ := by
    unfold bubbleExcess
    omega
  exact ⟨hBeta,(seam_increment n p d).trans (congrArg (fun x : ℕ =>
    (jetLength n : ℤ) - tri d + planeDim n p d - (x : ℤ)) hB)⟩

end
end BiranII.NativeOriginalCollisionInnerDefectComparison
