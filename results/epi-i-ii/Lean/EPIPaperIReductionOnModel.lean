import EPIMixedRankToSequence
import EPIPaperIEqualRayStrictNef
import EPIPaperIDirectionalNefCone

/-! One smoothed model suffices for §9, including strict positivity and reduction to finitely many equal orders. -/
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


variable [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}

theorem sequence_on_model (h : LocalModel e v f s P Z)
    (sl : EllipticEstimate h.smooth.actual f) (fa : FastEstimate h.fast_smooth.actual s) :
    sequenceRank equalUnit :=
  ranked_sequence sl fa (fun _ _ => proposition_four_one h)
    (on_smoothing h) h.fast_prime h.separate.1 (central_on h)

open EPI.TenSmall EPI.Ten.Nagata EPI.Sextic

structure Consequences (L : Type*) [Field L] : Prop where
  patch : ∃ U, equalUnit ∈ U ∧ asymptoticCone L U ∧ (∃ M, exactThroughout L U M) ∧
    ∀ w ∈ U, ∀ b : Ten → L × L, EPI.Ten.VeryGeneral b → Nef b (1:ℝ) w
  strict : ∀ b : Ten → L × L, EPI.Ten.VeryGeneral b →
    StrictlyNef b (Real.sqrt 10) (fun _ => 1)
  finite : ∃ M : ℕ, exactAfter M ∧
    (AllEqual ↔ ∀ d m : ℕ, m < M → Strip d m →
      genericDim (EPI.TenSmall.orders m) (d+1) ≤ (χ d m).toNat)

theorem consequences (L : Type*) [Field L] [CharZero L] (a : sequenceRank equalUnit) :
    Consequences L := by
  obtain ⟨U,g,r,h⟩ := cone_of_sequence L equal_pos a
  obtain ⟨M,k,t,j⟩ := sequence_reduction a
  exact ⟨⟨U,g,r,h,fun _ p _ b => nef_of_asymptotic_cone r p b.minimum⟩,
    fun _ b => real_strict t b,⟨M,k,j⟩⟩

theorem reduction_on_model (L : Type*) [Field L] [CharZero L] (h : LocalModel e v f s P Z)
    (sl : EllipticEstimate h.smooth.actual f) (fa : FastEstimate h.fast_smooth.actual s) :
    Consequences L :=
  consequences L (sequence_on_model h sl fa)

end
end EPI.Incidence.Coble.SmoothingWithArcs
