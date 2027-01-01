import EPIPaperIPropositionFourOne
import EPIUniformCentralModel

/-! Proposition 4.1 with a common smoothed surface and a common pair of optimal rows. -/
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

def ParametersOn (v : Ten → K × K) : Prop :=
  ∀ (D : ℕ → Div) (m : ℕ → ℝ),
    Along atTop D m EPI.Tail.r (fun _ => 1) →
    ∃ (p : ℕ → Powers) (z : ℕ → ℚ), Mixed.Limits atTop D m p z ∧
      ∀ᶠ i in atTop, Ready v (D i) (p i) (z i)

def CommonModel (e : FieldOfDefinition →+* K) : Prop :=
  ∃ v f s P Z, ∃ h : LocalModel e v f s P Z,
    OnOneSurface v f s ∧ ConormalPair v f s ∧ AllDisks v f s ∧
    CentralComparison h.fast_smooth.actual h.smooth.actual ∧
    LinkedComparison h.fast_smooth.actual h.smooth.actual ∧
    ParametersOn v ∧
    ∃ u l, Optimal v f s u l ∧ classOfRow v fast u ≠ 0 ∧ classOfRow v slow l ≠ 0 ∧
      UniformArcs v f s u l ∧
      ∀ m d, attains h.fast_smooth.actual h.smooth.actual m d ↔
        attainsAt h.fast_smooth.actual h.smooth.actual u l m d

theorem common_model [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    CommonModel e := by
  obtain ⟨v,f,s,P,Z,h,o,t,b,c,d,r⟩ := uniform_model e
  exact ⟨v,f,s,P,Z,h,o,t,b,c,d,fun _ _ => proposition_four_one h,r⟩

theorem complex_four_one : CommonModel (Marked.embed ℂ) := common_model _

end
end EPI.Incidence.Coble.SmoothingWithArcs
