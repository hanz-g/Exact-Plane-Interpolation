import EPIPaperICommonApplicationExactSlow

/-! For the fast row it suffices to test the particular image remaining after the slow row. -/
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

def Paired (D : Div) (P : Powers) (z : ℚ) : Prop :=
  Slow i C N D P z ∧
  profileSize i C G D R z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1) = 0 ∧
  FastTest F S R N D (EPI.Mixed.residual D P) z.den z.num.toNat P.a.toNat P.b.toNat
    (fastNeed D P z)

theorem choose_pair (b : Slow i C N D P z)
    (u : RanksFixed F D (EPI.Mixed.residual D P) z.den z.num.toNat P.a.toNat P.b.toNat
      (fastNeed D P z)) :
    ∃ R : C.rows, Paired F S R N D P z := by
  obtain ⟨A,t,j⟩ := u.choose F S N
  exact ⟨A,b,t,j⟩


end
end EPI.Incidence.Coble.TwoWeights.Applications
