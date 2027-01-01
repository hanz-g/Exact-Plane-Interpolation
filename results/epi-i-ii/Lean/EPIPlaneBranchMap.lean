import EPIPlaneBranchDomain

/-! The linear extension of a power-series parametrization is the underlying map of its algebra extension. -/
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

def branchMap (ρ : Coord s →ₐ[K] PowerSeries S) :
    (S ⊗[K] Coord s) →ₐ[S] PowerSeries S :=
  Algebra.TensorProduct.lift (Algebra.ofId S (PowerSeries S)) ρ (fun _ _ => Commute.all _ _)

theorem branchMap_tmul (ρ : Coord s →ₐ[K] PowerSeries S) (a : S) (x : Coord s) :
    branchMap ρ (a ⊗ₜ[K] x) = a • ρ x := by
  rw [branchMap,Algebra.TensorProduct.lift_tmul,Algebra.smul_def]
  rfl

theorem branchMap_val (ρ : Coord s →ₐ[K] PowerSeries S) (x : Coord s) :
    branchMap ρ (1 ⊗ₜ[K] x) = ρ x := by
  rw [branchMap_tmul,one_smul]

theorem branchMap_linear (ρ : Coord s →ₐ[K] PowerSeries S) :
    (branchMap ρ).toLinearMap = ρ.toLinearMap.liftBaseChange S := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.liftBaseChange_tmul,AlgHom.toLinearMap_apply,branchMap_tmul]
    rfl
  | add x y p q => rw [map_add,map_add,p,q]

end
end EPI.Incidence.Coble.SmoothingWithArcs
