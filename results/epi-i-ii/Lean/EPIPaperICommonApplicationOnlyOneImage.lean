import EPIPaperICommonApplicationFiniteSlow

/-! The order of the tests is fixed. A single slow row determines exactly one subspace for the fast calculation. -/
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

open CurveEuler (HasGenus)
variable [IsIntegral G.ideal.subscheme] [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))]
    (u : Lift.MeetsAway C G) (b : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1)

def OneImage (D : Div) (P : Powers) (z : ℚ) : Prop :=
  ∃ (N : G.rows), TwoSheets i C N D P.b.toNat ∧
    ∃ R : C.rows,
      profileSize i C G D R z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1) = 0 ∧
      FastTest F S R N D (EPI.Mixed.residual D P) z.den z.num.toNat P.a.toNat P.b.toNat
        (fastNeed D P z)

def TwoTests : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    OneImage F S D (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
    EPI.Tail.r (fun _ => 1)

include u b in
theorem pairs_of_tests (k : TwoTests F S) : PairTests F S := by
  apply cone_of_sequences
  intro q a g
  filter_upwards [pull_cone k g,pull_cone full_interval g] with j h e
  intro d t
  obtain ⟨N,s,R,y,r⟩ := h d t
  exact ⟨N,R,sheets_suffice N u b t e s,y,r⟩


end
end EPI.Incidence.Coble.TwoWeights.Applications
