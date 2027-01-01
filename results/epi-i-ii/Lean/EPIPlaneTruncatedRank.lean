import EPIPlaneFiniteBranch
import EPIEllipticFrameTruncation
import EPIEllipticBranchBound

/-! An upper bound on rank needs only finite jet comparisons. The frame is arbitrary and may be chosen after the cutoff. -/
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

variable {a g : PowerSeries (PowerSeries S)}

theorem truncated_faithful (h : s ≠ 0) (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (t : SimpleZero (ρ (res s f))) (e : V ≤ boundedFamily s d m n)
    (w : LocalChange a g) (p : s.totalDegree*d < r) :
    Function.Injective (((cutRows n r).comp (pullFrame n a g)).comp (branchRead V ρ)) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x k
  apply finite_branch h i t e x
  exact fun j u b => w.rectangular (x:=branchRead V ρ x) (r:=r) k j u (b.trans_lt p)

theorem truncated_rank [FiniteDimensional K V] (h : s ≠ 0)
    (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (t : SimpleZero (ρ (res s f))) (e : V ≤ boundedFamily s d m n)
    (w : LocalChange a g) (p : s.totalDegree*d < r)
    {U : Type*} [AddCommGroup U] [Module S U] [FiniteDimensional S U]
    (L : U →ₗ[S] Rows S n)
    (q : ∀ x : V, ∃ y : U, AgreeThrough r (L y) (pullFrame n a g (fun i => ρ (x.val i)))) :
    finrank K V ≤ finrank S U := by
  apply projectedBound (ρ:=ρ) _ (truncated_faithful h i t e w p) ((cutRows n r).comp L)
  intro x
  obtain ⟨y,u⟩ := q x
  exact ⟨y,agree_iff.mp u⟩

end
end EPI.Incidence.Coble.SmoothingWithArcs
