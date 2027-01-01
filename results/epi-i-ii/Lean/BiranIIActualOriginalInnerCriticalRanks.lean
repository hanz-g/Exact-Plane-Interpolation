import BiranIIOriginalFiniteFirstCanonicalPolynomialReadback
import BiranIIOriginalFiniteFirstOrdinaryEuler
import BiranIIBubbleCokernel
import EPI.CriticalTests

/-! Paper II, Theorem A: the two actual inner-plane cohomology conditions, on the same labelled
ordinary plane blowup, give precisely the zero kernel and zero cokernel of the native adjacent
jet tests. At a = 0 the upper test is deduced from the single square test, not imposed. The
resulting interpolation is exact in every strict degree cutoff. -/
namespace BiranII.OriginalInnerCriticalRanks
open AlgebraicGeometry CategoryTheory Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalFiniteFirstCanonicalPolynomialReadback
open BiranII.OriginalFiniteFirstOrdinaryEuler
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
variable {k : Type u} [Field k] {ι : Type v} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_inner_hZero_jet_kernel
    (p : ι → k × k) (hp : Function.Injective p) (n : ι → ℕ) (D : ℕ) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
    Module.finrank k Γ(originalFiniteProjectiveWeightedLine p n (D : ℤ),⊤) =
      planeDim n p (D+1) := by
  classical
  intro Y overY
  let _ : Y.Over (Spec (.of k)) := overY
  let D₀ := Proj.twistingSheaf (grade k) (D : ℤ)
  obtain ⟨E,_⟩ :=
    (show ReadAt (Y := originalPlane k) (Proj.toSpecCoeff (grade k))
      (fun j => originalPointX₀ (p j).1 (p j).2) D₀ n p D
      (fun c => Proj.toTwistingSheaf (grade k) (rfl : (D : ℤ) = D) ⊤
        (formsOfJetCoefficients D c)) from
      actual_original_finite_first_canonical_polynomial_readback p hp n D)
  have E' : Γ(originalFiniteProjectiveWeightedLine p n (D : ℤ),⊤) ≃ₗ[k]
      LinearMap.ker (atSites n p (D+1)) := E
  exact E'.finrank_eq

variable [CharZero k]

theorem actual_original_inner_critical_ranks
    (p : ι → k × k) (hp : Function.Injective p) (n : ι → ℕ) (r : ℕ)
    (hn : ∃ i, 0 < n i) (hc : critical (jetLength n) r) :
    let Y := (originalFiniteProjectiveCenter p).blowup
    let _ : Y.Over (Spec (.of k)) := ⟨originalGlobalFirstGround p⟩
    Module.finrank k Γ(originalFiniteProjectiveWeightedLine p n ((r : ℤ)-1),⊤) = 0 →
    (tri r < jetLength n →
      Module.finrank k (Cohomology (originalFiniteProjectiveWeightedLine p n (r : ℤ)) 1) = 0) →
    planeDim n p r = 0 ∧ Subsingleton (bubbleCokernel n p r) ∧
      ∀ d : ℕ, planeExact n p d := by
  classical
  intro Y overY h₀ h₁
  let _ : Y.Over (Spec (.of k)) := overY
  have hr : 0 < r := critical_positive hn hc
  have hCast : ((r-1 : ℕ) : ℤ) = (r : ℤ)-1 := by omega
  have hCut : r-1+1 = r := by omega
  have hLowRank : Module.finrank k Γ(originalFiniteProjectiveWeightedLine p n
      ((r-1 : ℕ) : ℤ),⊤) = planeDim n p (r-1+1) :=
    actual_original_inner_hZero_jet_kernel p hp n (r-1)
  rw [hCast,hCut] at hLowRank
  have hLow : planeDim n p r = 0 := hLowRank.symm.trans h₀
  have hExactLow : planeExact n p r := by
    unfold planeExact
    exact hLow.trans (Nat.sub_eq_zero_of_le hc.1).symm
  have hExactUpper (hPos : tri r < jetLength n) : planeExact n p (r+1) := by
    let L := originalFiniteProjectiveWeightedLine p n (r : ℤ)
    have hE : eulerCharBelow k Y L 2 =
        ((r+2).choose 2 : ℤ) - (jetLength n : ℤ) :=
      (actual_original_finite_first_ordinary_nonnegative_euler p hp n r).2.2.2 0
    have hChoose : ((r+2).choose 2 : ℤ) = (tri (r+1) : ℤ) := by
      have hA : 2 * (r+2).choose 2 = (r+2)*(r+1) :=
        (Nat.two_mul_choose_two (r+2)).trans
          (congrArg (fun x : ℕ => (r+2)*x) (by omega))
      have hB : 2 * tri (r+1) = (r+2)*(r+1) := by
        rw [tri_double]
        ring
      exact_mod_cast (show (r+2).choose 2 = tri (r+1) by omega)
    have hZero : Module.finrank k (Cohomology L 0) = Module.finrank k Γ(L,⊤) :=
      (cohomologyZeroBaseLinearEquiv k Y L).finrank_eq
    have hOne : Module.finrank k (Cohomology L 1) = 0 := h₁ hPos
    have hRank : Module.finrank k Γ(L,⊤) = planeDim n p (r+1) :=
      actual_original_inner_hZero_jet_kernel p hp n r
    rw [eulerCharBelow_two,hZero,hOne,hRank,hChoose] at hE
    unfold planeExact
    omega
  have hAll : ∀ d : ℕ, planeExact n p d :=
    (all_cutoffs_iff (n := n) (p := p) hc).mpr ⟨hExactLow,hExactUpper⟩
  exact ⟨hLow,(bubble_coker_iff n p r hc).mpr (hAll (r+1)),hAll⟩

end
end BiranII.OriginalInnerCriticalRanks
