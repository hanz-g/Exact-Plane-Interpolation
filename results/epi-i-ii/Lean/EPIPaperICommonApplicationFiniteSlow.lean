import EPIPaperICommonApplicationReduction

/-! One parameter and two finite rectangular comparisons for a single slow row. -/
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

def TwoSheets (i : Function.Injective v) (C : Realized K (strict v fast))
    (N : G.rows) (D : Div) (c : ℕ) : Prop :=
  ∃ (t : AtTrace (K:=K) (traceIdeal G C.ideal) K) (k : FrameAt i t N D),
    k.Parameter ∧ k.Test c

include u b in
theorem sheets_suffice (p : Prepared v D m P z) (f : FullInterval D m)
    (h : TwoSheets i C N D P.b.toNat) : Slow i C N D P z := by
  obtain ⟨t,k,j,L,M,_,_,_,_,_,τ₀,τ₁,e,l⟩ := h
  exact read_slow N p.ready p.cap (k.rectangle u b p.basic j p.range f le_rfl e l)


end
end EPI.Incidence.Coble.TwoWeights.Applications
