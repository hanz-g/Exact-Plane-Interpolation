import BiranIIActualOriginalInnerCriticalRanks

/-! Paper II, Theorem 3.1: the two defects of the literal ordinary inner projective plane with
arbitrary nonnegative twisting index, including the degree -1 lower test at index zero. No
critical rank, nonspeciality, or empty inner system hypothesis is made. -/
namespace BiranII.OriginalInnerArbitraryDefects
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalInnerCriticalRanks
open BiranII.OriginalFiniteFirstOrdinaryEuler
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.OriginalLabelledPointDisjointness EPIPaperI.CriticalOriginalProjectivePlaneProper
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open EPI.Incidence.Coble.ProperBridge
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

variable [CharZero k]

theorem actual_original_inner_gamma
    (p : ι → k × k) (hp : Function.Injective p) (n : ι → ℕ) (d : ℕ) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
    Module.finrank k (Cohomology (originalFiniteProjectiveWeightedLine p n (d : ℤ)) 1) =
        Module.finrank k (Targets k n ⧸ LinearMap.range (atSites n p (d+1))) := by
  classical
  intro Y overY
  let _ : Y.Over (Spec (.of k)) := overY
  let L := originalFiniteProjectiveWeightedLine p n (d : ℤ)
  have hE : eulerCharBelow k Y L 2 =
      ((d+2).choose 2 : ℤ) - (jetLength n : ℤ) :=
    (actual_original_finite_first_ordinary_nonnegative_euler p hp n d).2.2.2 0
  have hChoose : ((d+2).choose 2 : ℤ) = (tri (d+1) : ℤ) := by
    have hA : 2 * (d+2).choose 2 = (d+2)*(d+1) :=
      (Nat.two_mul_choose_two (d+2)).trans
        (congrArg (fun x : ℕ => (d+2)*x) (by omega))
    have hB : 2 * tri (d+1) = (d+2)*(d+1) := by
      rw [tri_double]
      ring
    exact_mod_cast (show (d+2).choose 2 = tri (d+1) by omega)
  have hZero : Module.finrank k (Cohomology L 0) = Module.finrank k Γ(L,⊤) :=
    (cohomologyZeroBaseLinearEquiv k Y L).finrank_eq
  have hRank : Module.finrank k Γ(L,⊤) = planeDim n p (d+1) :=
    actual_original_inner_hZero_jet_kernel p hp n d
  have hR := (atSites n p (d+1)).finrank_range_add_finrank_ker
  rw [lower_dimension] at hR
  have hC := (LinearMap.range (atSites n p (d+1))).finrank_quotient_add_finrank
  rw [target_dimension] at hC
  rw [eulerCharBelow_two,hZero,hRank,hChoose] at hE
  unfold planeDim at hE
  change Module.finrank k (Cohomology L 1) =
    Module.finrank k (Targets k n ⧸ LinearMap.range (atSites n p (d+1)))
  omega

end
end BiranII.OriginalInnerArbitraryDefects
