import EPIUniformContactArcs

/-! One pair on the actual smoothed surface. Uncountability comes
from the Laurent series parameter, not from the constant field. -/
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
variable {v : Ten → K × K} {f s : Bin K}
  {D T : Div} {a c q p : ℕ} {es ef ts : ℤ}

theorem series_uncountable (K : Type*) [Field K] : Uncountable (PowerSeries K) := by
  rw [uncountable_iff_forall_not_surjective]
  intro g h
  obtain ⟨n,t⟩ := h (PowerSeries.mk fun i => PowerSeries.coeff i (g i) + 1)
  have a := congrArg (PowerSeries.coeff n) t
  rw [PowerSeries.coeff_mk] at a
  exact one_ne_zero (add_left_cancel (show PowerSeries.coeff n (g n) + 1 =
    PowerSeries.coeff n (g n) + 0 by rw [add_zero]; exact a.symm))

theorem geometric_uncountable (K : Type*) [Field K] : Uncountable (Geometric K) := by
  let _ := series_uncountable K
  exact (generic_inj K).uncountable

def UniformModel (e : FieldOfDefinition →+* K) : Prop :=
  ∃ v f s P Z, ∃ h : LocalModel e v f s P Z,
    OnOneSurface v f s ∧ ConormalPair v f s ∧ AllDisks v f s ∧
    CentralComparison h.fast_smooth.actual h.smooth.actual ∧
    LinkedComparison h.fast_smooth.actual h.smooth.actual ∧
    ∃ u l, Optimal v f s u l ∧ classOfRow v fast u ≠ 0 ∧ classOfRow v slow l ≠ 0 ∧
      UniformArcs v f s u l ∧
      ∀ m d, attains h.fast_smooth.actual h.smooth.actual m d ↔
        attainsAt h.fast_smooth.actual h.smooth.actual u l m d

theorem uniform_model [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K) :
    UniformModel e := by
  let _ := geometric_uncountable K
  obtain ⟨v,f,s,P,Z,h,o,c,b,r,t⟩ := linked_model e
  obtain ⟨u,l,m,x,y,a⟩ := optimal_pair o b
  exact ⟨v,f,s,P,Z,h,o,c,b,r,t,u,l,m,x,y,a,fun _ _ => attains_iff m⟩

theorem complex_uniform : UniformModel (Marked.embed ℂ) := uniform_model _

end
end EPI.Incidence.Coble.SmoothingWithArcs
