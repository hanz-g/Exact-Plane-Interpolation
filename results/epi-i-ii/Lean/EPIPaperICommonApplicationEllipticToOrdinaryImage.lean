import EPIPaperICommonApplicationUniformEllipticRanks
import EPIPaperICommonApplicationSeparateMatches

/-! Use the two ranks themselves to pair the surviving system with its actual fast image -/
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



theorem MarkedRows.pair_from_ranks (p : Prepared v D m P z)
    (h : A.ellipticRanks D m) (k : A.FastMatch D P z) : LocalPair A.X A.Y D P z := by
  obtain ⟨N,r,t⟩ := k
  let _ := A.integralS
  have u := h _ _ _ p.range N r
  exact ⟨_,read_jets A.S N (read_slow N p.ready p.cap u),t⟩

theorem MarkedRows.ranks_to_sequence [CharZero K] [IsAlgClosed K] [Infinite K]
    (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s)
    (cmp : CentralComparison A.X A.Y) (surf : SurfaceTest v)
    (h : A.PropositionFiveOne) (k : A.fastMatches) :
    sequenceRank equalUnit := by
  intro n d p a y e
  obtain ⟨σ,t,g⟩ := sorted_sequence p a y e
  filter_upwards [pull_cone h g,pull_cone k g,pull_cone (prepare surf) g] with j u b r
  have l := A.pair_from_ranks r u (b (t j) r)
  exact (central_sharp cmp
    (local_attainment r.ready l (σ:=σ j) (n:=n j) (d:=d j) rfl o pr sep)).1

end
end EPI.Incidence.Coble.TwoWeights.Applications
