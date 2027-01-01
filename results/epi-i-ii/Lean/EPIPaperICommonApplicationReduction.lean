import EPIPaperICommonApplicationSortAndScale

/-! Reduction to one actual slow row and one subsequent fast row for each sorted critical system. -/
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
variable [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]
open EPI.Mixed (select speed)

def PairTests : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    ∃ (N : G.rows) (R : C.rows), Paired F S R N D (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
      EPI.Tail.r (fun _ => 1)

theorem direction [IsAlgClosed K] (u : Lift.Prescribed F S)
    (nf : ¬ f ∣ s) (ns : ¬ s ∣ f) (s₀ : SurfaceTest v) (j : PairTests F S) :
    sequenceRank equalUnit := by
  intro n d p a b e
  obtain ⟨σ,k,g⟩ := sorted_sequence p a b e
  filter_upwards [pull_cone j g,pull_cone (prepare s₀) g] with t m r
  obtain ⟨N,R,h⟩ := m (k t) r
  exact upper_of_exact (exact_pair F S R N u nf ns r.basic.1 r.ready h)


end
end EPI.Incidence.Coble.TwoWeights.Applications
