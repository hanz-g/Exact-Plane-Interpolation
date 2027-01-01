import EPIPaperICommonApplicationScalarRanks
import EPIPaperICommonApplicationVariableData

/-! Pair the scalar elliptic tests with the original fast readout of precisely the same residual system and marked extension. -/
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


def MarkedRows.scalarData (D : Div) (P : Powers) (z : ℚ) : Prop :=
  ∃ (N : A.G.rows) (c : A.ScalarFrame N D) (n : ℕ), P.b.toNat = n+1 ∧
    Function.Injective (c.matrix n (EPI.Elliptic.lower P.a (EPI.Mixed.numbers D).x n z)) ∧
    Function.Injective (c.matrix (n+1) (EPI.Elliptic.higher P.a (EPI.Mixed.numbers D).x n z)) ∧
    AtImage A.X D (EPI.Mixed.residual D P) s
      (output A.Y D f (A.S.row (A.G.cls N)) z.num.toNat z.den P.b.toNat P.a.toNat)
      z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z).toNat

theorem MarkedRows.pair_of_scalars (d : Prepared v D m P z) (h : A.scalarData D P z) :
    LocalPair A.X A.Y D P z := by
  obtain ⟨N,c,n,e,a,b,R⟩ := h
  let _ := A.integralS
  let _ := A.smoothS
  have r : EllipticConclusion A.i N D A.C P.a P.b.toNat z := by
    rw [e]
    exact c.scalar_ranks d.basic (e ▸ d.range) a b
  exact ⟨_,read_jets A.S N (read_slow N d.ready d.cap r),R⟩

def MarkedRows.scalarTests : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    A.scalarData D (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.scalar_sequence [CharZero K] [IsAlgClosed K] [Infinite K]
    (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s)
    (cmp : CentralComparison A.X A.Y) (surf : SurfaceTest v) (t : A.scalarTests) :
    sequenceRank equalUnit := by
  intro n d p a y e
  obtain ⟨σ,k,g⟩ := sorted_sequence p a y e
  filter_upwards [pull_cone t g,pull_cone (prepare surf) g] with j h r
  have w := A.pair_of_scalars r (h (k j) r)
  exact (central_sharp cmp
    (local_attainment r.ready w (σ:=σ j) (n:=n j) (d:=d j) rfl o pr sep)).1

end
end EPI.Incidence.Coble.TwoWeights.Applications
