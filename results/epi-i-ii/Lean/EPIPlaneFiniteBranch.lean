import EPIPlaneBranchBezout
import EPIBranchReadback

/-! Uniform detection of vector-valued plane sections by one finite branch. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

open LinearMap
open MvPolynomial (totalDegree_mul totalDegree_mul_of_isDomain restrictTotalDegree mem_restrictTotalDegree)
open scoped TensorProduct
variable {d m r : ℕ}

variable {ρ : Coord s →ₐ[K] PowerSeries S}

variable {V : Submodule K (Fin (n+1) → Coord s)}

theorem read_mem_piece (e : V ≤ boundedFamily s d m n) (x : S ⊗[K] V)
    (j : Fin (n+1)) : branchRead V ρ x j ∈ seriesPiece ρ d := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,Pi.add_apply]; exact Submodule.add_mem _ h k
  | tmul a x =>
    rw [branchApply]
    apply Submodule.smul_mem
    have b : x.val j ∈ degreeSpace s d (j.val*m) := e x.property j (Set.mem_univ _)
    rw [degreeSpace] at b
    split at b
    · obtain ⟨p,r,u⟩ := b
      rw [series_span]
      exact Submodule.subset_span ⟨p,((mem_restrictTotalDegree ..).mp r).trans
        (Nat.sub_le ..),congrArg ρ u⟩
    rw [Submodule.mem_bot] at b
    rw [b,map_zero]
    exact Submodule.zero_mem _

theorem finite_branch (h : s ≠ 0) (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (a : SimpleZero (ρ (res s f))) (e : V ≤ boundedFamily s d m n)
    (x : S ⊗[K] V) (c : ∀ j, ∀ k ≤ s.totalDegree*d,
      PowerSeries.coeff k (branchRead V ρ x j) = 0) : x = 0 := by
  apply branchInjective V ρ i
  rw [map_zero]
  funext j
  exact branch_separation h i a (read_mem_piece e x j) (c j)

end
end EPI.Incidence.Coble.SmoothingWithArcs
