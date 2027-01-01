import EPIPaperICommonApplicationLocalAttainment

/-! Deduce the critical sequence from the sheet comparison and one genus-two branch on the same smoothing. -/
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
variable {g : C.group → Coker v fast} {l : G.group → Coker v slow}
    (F : Readings i C G X s g) (S : Readings i G C Y f l)
    (R : C.rows) (N : G.rows)
open EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image
variable {T : Div} {q p a c e : ℕ}

open CurveEuler (HasGenus)
variable [IsIntegral G.ideal.subscheme] [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))]
    (u : Lift.MeetsAway C G) (b : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1)

def LocalTests (S : Readings i G C Y f l) (X : Actual v fast f) : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    SheetPole S X D (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
    EPI.Tail.r (fun _ => 1)

include u b in
theorem local_sequence [CharZero K] [IsAlgClosed K] [Infinite K]
    (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s)
    (cmp : CentralComparison X Y) (surf : SurfaceTest v) (t : LocalTests S X) :
    sequenceRank equalUnit := by
  intro n d p a y e
  obtain ⟨σ,k,g⟩ := sorted_sequence p a y e
  filter_upwards [pull_cone t g,pull_cone (prepare surf) g,pull_cone full_interval g]
    with j h r l
  have w := local_pair S u b r l (h (k j) r)
  exact (central_sharp cmp
    (local_attainment r.ready w (σ:=σ j) (n:=n j) (d:=d j) rfl o pr sep)).1


end
end EPI.Incidence.Coble.TwoWeights.Applications
