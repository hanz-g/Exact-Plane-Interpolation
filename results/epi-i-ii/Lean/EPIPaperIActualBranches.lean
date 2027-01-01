import EPIPlaneCenteredSeries
import EPIPaperIReductionOnModel

/-! Actual crossing on the common model in I §2. Arbitrary parameters over any extension for both branches. -/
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


variable {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}


open scoped TensorProduct

def BranchCoordinates {L : Type u} [Field L] (S : Type u) [Field S] [Algebra L S]
    (s f : Bin L) (p : Fin 2 → L) : Prop :=
  ∀ x : PowerSeries S, PowerSeries.constantCoeff x = 0 → x ≠ 0 →
    ∃ ρ : Coord s →ₐ[L] PowerSeries S, AtPoint ρ p ∧ ρ (res s f) = x ∧
      Function.Injective (ρ.toLinearMap.liftBaseChange S)

theorem both_coordinates (h : LocalModel e v f s P Z) (S : Type u)
    [Field S] [Algebra (Geometric K) S] :
    BranchCoordinates S s f P ∧ BranchCoordinates S f s P := by
  have q := h.single.cross
  refine ⟨fun _ a b => parameterized_branch h.slow_prime q a b,?_⟩
  have d : ¬ FastSmooth.Tangent P s f := by
    intro y
    apply q.2.2.2
    intro i j
    rw [mul_comm,y j i,mul_comm]
  exact fun _ a b => parameterized_branch h.fast_prime ⟨q.1,q.2.2.1,q.2.1,d⟩ a b

end
end EPI.Incidence.Coble.SmoothingWithArcs
