import EPIPlaneBranchDimension
import EPIPlaneBranchMap

/-! A nonconstant formal branch of an integral plane curve is faithful even after extension of coefficients. -/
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

theorem centered_branch [IsAlgClosed K] (ps : Prime s) (ρ : Coord s →ₐ[K] PowerSeries S)
    {x : Coord s} (a : PowerSeries.X ∣ ρ x) (b : ρ x ≠ 0) :
    Function.Injective (ρ.toLinearMap.liftBaseChange S) := by
  have := plane_domain S ps
  have := plane_dimension S ps.ne_zero
  rw [← branchMap_linear]
  apply faithful_of_centered (branchMap ρ).toRingHom (x:= (1:S) ⊗ₜ[K] x)
  · change PowerSeries.X ∣ branchMap ρ _
    rwa [branchMap_val]
  change branchMap ρ _ ≠ 0
  rwa [branchMap_val]

theorem branch_of_first [IsAlgClosed K] (ps : Prime s) (ρ : Coord s →ₐ[K] PowerSeries S)
    {x : Coord s} (a : PowerSeries.constantCoeff (ρ x) = 0) (b : PowerSeries.coeff 1 (ρ x) ≠ 0) :
    Function.Injective (ρ.toLinearMap.liftBaseChange S) := by
  refine centered_branch ps ρ (x:=x) (PowerSeries.X_dvd_iff.mpr a) ?_
  intro e
  exact b (by rw [e,map_zero])

end
end EPI.Incidence.Coble.SmoothingWithArcs
