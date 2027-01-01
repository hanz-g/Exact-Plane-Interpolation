import EPIPaperICommonApplicationMarkedRows

/-! On one marked pair it suffices to verify either the geometric ranks or the local tests. -/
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

def MarkedRows.tests : Prop := PairTests A.F A.S ∨ LocalTests A.S A.X

theorem MarkedRows.tests_of_sheets (h : TwoTests A.F A.S) : A.tests := by
  let _ := A.integralS
  let _ := A.smoothS
  exact Or.inl (pairs_of_tests A.F A.S A.meet A.genusS h)

theorem MarkedRows.sequence [CharZero K] [IsAlgClosed K] [Infinite K]
    (o : OnOneSurface v f s) (pr : Prime f) (sep : ¬ f ∣ s) (sep' : ¬ s ∣ f)
    (cmp : CentralComparison A.X A.Y) (surf : SurfaceTest v) (t : A.tests) :
    sequenceRank equalUnit := by
  let _ := A.integralS
  rcases t with h|h
  · let _ := A.integralF
    exact direction A.F A.S A.prescribed sep sep' surf h
  let _ := A.smoothS
  exact local_sequence A.S A.meet A.genusS o pr sep cmp surf h


end
end EPI.Incidence.Coble.TwoWeights.Applications
