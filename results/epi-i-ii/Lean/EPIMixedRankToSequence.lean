import EPIMixedTwoInputs
import EPIPaperIEqualTailFromCone

/-! I §9, from the two geometric ranks to the critical tests and a common exact cone in all degrees. -/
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

variable {v : Ten → K × K} {f s : Bin K}
variable {X : Actual v fast f} {Y : Actual v slow s}
variable {D : Div} {P : Powers} {z : ℚ}
variable {m : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten}

theorem ranked_tail [Infinite K] (sl : EllipticEstimate Y f) (fa : FastEstimate X s)
    (ok : ParametersOn v) (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s) :
    centralTail X Y := by
  intro n d _ a u e _
  choose σ _ r using fun t => Slots.relabel (fun i => (n t i:ℤ))
  have g := along_critical n d σ a u e
  obtain ⟨p,z,b,k⟩ := ok _ _ g
  obtain ⟨t,h,j⟩ := (eventually_both sl fa g b (fun i => r i) k).exists
  exact ⟨t,j.attainment h rfl o pr sep⟩

theorem ranked_sequence [Infinite K] (sl : EllipticEstimate Y f) (fa : FastEstimate X s)
    (ok : ParametersOn v) (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s)
    (c : CentralComparison X Y) : sequenceRank equalUnit :=
  central_sequence c (ranked_tail sl fa ok o pr sep)

def FullCone (L : Type*) [Field L] : Prop :=
  ∃ U, equalUnit ∈ U ∧ asymptoticCone L U ∧ ∃ M, exactThroughout L U M

theorem ranked_cone (L : Type*) [Field L] [CharZero L] [Infinite K]
    (sl : EllipticEstimate Y f) (fa : FastEstimate X s)
    (ok : ParametersOn v) (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s)
    (c : CentralComparison X Y) : FullCone L :=
  cone_of_sequence L equal_pos (ranked_sequence sl fa ok o pr sep c)

end
end EPI.Incidence.Coble.SmoothingWithArcs
