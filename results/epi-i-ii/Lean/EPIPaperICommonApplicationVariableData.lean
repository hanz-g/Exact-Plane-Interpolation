import EPIPaperICommonGermVectorMovingPair
import EPIPaperICommonApplicationFrameData

/-! Unrelated slow parameters suffice. The fast test is still taken on precisely the same residual image. -/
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

def MarkedRows.variableData (D : Div) (P : Powers) (z : ℚ) : Prop :=
  ∃ (N : A.G.rows) (t : AtTrace (K:=K) (traceIdeal A.G A.C.ideal) K) (b : FrameAt A.i t N D),
    b.Parameter ∧ (∀ h : Nonnegative D, b.VariableTest h P.b.toNat) ∧
    AtImage A.X D (EPI.Mixed.residual D P) s
      (output A.Y D f (A.S.row (A.G.cls N)) z.num.toNat z.den P.b.toNat P.a.toNat)
      z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z).toNat

theorem MarkedRows.pair_of_variables (d : Prepared v D m P z)
    (l : FullInterval D m) (a : StrongInterval D m) (h : A.variableData D P z) :
    LocalPair A.X A.Y D P z := by
  obtain ⟨N,t,b,p,H,R⟩ := h
  let _ := A.integralS
  let _ := A.smoothS
  have r := b.variable_rank A.meet A.genusS d.basic p d.range l a (H d.basic)
  exact ⟨_,read_jets A.S N (read_slow N d.ready d.cap r),R⟩

def MarkedRows.variableTests : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    A.variableData D (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.variable_sequence [CharZero K] [IsAlgClosed K] [Infinite K]
    (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s)
    (cmp : CentralComparison A.X A.Y) (surf : SurfaceTest v) (t : A.variableTests) :
    sequenceRank equalUnit := by
  intro n d p a y e
  obtain ⟨σ,k,g⟩ := sorted_sequence p a y e
  filter_upwards [pull_cone t g,pull_cone (prepare surf) g,pull_cone full_interval g,
    pull_cone strong_interval g] with j h r l b
  have w := A.pair_of_variables r l b (h (k j) r)
  exact (central_sharp cmp
    (local_attainment r.ready w (σ:=σ j) (n:=n j) (d:=d j) rfl o pr sep)).1

end
end EPI.Incidence.Coble.TwoWeights.Applications
