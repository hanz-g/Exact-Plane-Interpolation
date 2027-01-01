import EPIPaperICommonApplicationSmallFastSelection

/-! A single small transverse slice on the fast curve suffices for all paired tests -/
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
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image



def MarkedRows.selectedSmall (N : A.G.rows) : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    A.smallFastTest N D (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.pair_on_small (N : A.G.rows) (t : A.G.cls N ≠ 0)
    (u : A.PropositionFiveOne) (k : A.selectedSmall N) : PairTests A.F A.S := by
  apply cone_of_sequences
  intro q a r
  filter_upwards [pull_cone u r,pull_cone k r] with j x y
  intro d p
  obtain ⟨R,b,f⟩ := A.small_fast_rank N (y d p)
  exact ⟨N,R,read_slow N p.ready p.cap (x _ _ _ p.range N t),b,f⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
