import EPIPaperICommonGermVectorFullPair
import EPIPaperICommonApplicationOneMarking

/-! Two homogeneous frame tests on whole bases followed by the genus-two test on just their actual residual image. -/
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

def MarkedRows.frameData (D : Div) (P : Powers) (z : ℚ) : Prop :=
  ∃ (N : A.G.rows) (t : AtTrace (K:=K) (traceIdeal A.G A.C.ideal) K) (b : FrameAt A.i t N D),
    b.Parameter ∧ (∀ h : Nonnegative D, b.HomogeneousTest h P.b.toNat) ∧
    AtImage A.X D (EPI.Mixed.residual D P) s
      (output A.Y D f (A.S.row (A.G.cls N)) z.num.toNat z.den P.b.toNat P.a.toNat)
      z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z).toNat

theorem MarkedRows.sheets_of_data (d : Prepared v D m P z)
    (l : FullInterval D m) (a : StrongInterval D m) (h : A.frameData D P z) :
    SheetPole A.S A.X D P z := by
  obtain ⟨N,t,b,p,H,R⟩ := h
  exact ⟨N,⟨t,b,p,b.homogeneous_test d.range l a (H d.basic)⟩,R⟩

def MarkedRows.finiteTests : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    A.frameData D (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.of_finiteTests (s : A.finiteTests) : A.tests := by
  apply Or.inr
  apply cone_of_sequences
  intro d m h
  filter_upwards [pull_cone s h,pull_cone full_interval h,pull_cone strong_interval h] with i a l g
  exact fun c p => A.sheets_of_data p l g (a c p)

end
end EPI.Incidence.Coble.TwoWeights.Applications
