import EPIPaperICommonApplicationAllAlong

/-! One set of powers and a single speed on a fixed cone. The two curve calculations use the identical residual. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}

structure Prepared (v : Ten → K × K) (D : Div) (m : ℝ) (P : Powers) (z : ℚ) : Prop where
  basic : Nonnegative D
  ready : Ready v D P z
  range : RangeData D m P.a P.b.toNat z
  cap : (P.b : ℝ) ≤ 0.095*m
  window : EPI.Mixed.Window D P z

theorem prepare [IsAlgClosed K] (s : SurfaceTest v) :
    ConeEventually (fun D m => Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
      EPI.Tail.r (fun _ => 1) := by
  apply cone_of_sequences
  intro q u g
  filter_upwards [g.ready s,g.limits.window,cap_along g,pull_cone positive_interval g]
    with j k r a d
  exact ⟨d.1,k,(slow_interval k a).1,a,r⟩

theorem Prepared.fast_data (t : Prepared v D m P z) (p : Slots.placed D.2) : FastData D P z :=
  SmoothingWithArcs.fast_data t.ready t.window p


end
end EPI.Incidence.Coble.TwoWeights.Applications
