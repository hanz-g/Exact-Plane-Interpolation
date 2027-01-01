import EPIPaperICommonNefSpeciality
import EPIPaperICommonGermComparisonTests
import EPIEllipticMixedProfiles
import EPIPaperIMovingReduction
/-! The exact mixed parameters satisfy the full real elliptic range with the same rational speed. -/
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

theorem slow_interval (r : Ready v D P z) (c : (P.b : ℝ) ≤ 0.095*m) :
    RangeData D m P.a P.b.toNat z ∧
    (P.b.toNat : ℤ) - P.a - (EPI.Mixed.numbers D).x -
      EPI.Elliptic.loss P.a (EPI.Mixed.numbers D).x P.b.toNat z =
        pair (EPI.Mixed.residual D P) slow - slowNeed D P z := by
  obtain ⟨_,d,k⟩ := (slow_data r).counts
  have b := r.contact.right
  rw [show P.b.toNat-1+1 = P.b.toNat by omega] at k
  have y : (P.b.toNat:ℤ) = P.b := by omega
  have e : (P.b.toNat:ℝ) = P.b := by exact_mod_cast y
  have f : (EPI.Mixed.numbers D).x = -pair D slow := rfl
  refine ⟨⟨e.trans_le c,by linarith [r.contact.lower],r.contact.upper.le,?_,?_,?_⟩,?_⟩
  · rw [e]
    linarith [r.contact.gap]
  · rw [f,k]
    exact (slow_data r).loss.1
  · rw [f,k,y,← d]
    exact sub_nonneg.mp (slow_data r).top.1
  rw [f,k,y,d]

theorem weights (h : Contact P z) :
    TwoWeights.order z.num.toNat z.den P.b.toNat P.a.toNat =
      slowWeights P.a P.b.toNat z := by
  funext j
  unfold slowWeights
  rw [← quotient_rat (v:=z) (by linarith [h.lower]) _ _ _ (min_le_right _ _),
    TwoWeights.order,TwoWeights.order,show P.b.toNat - min j P.b.toNat = P.b.toNat-j by omega]


end
end EPI.Incidence.Coble.TwoWeights.Applications
