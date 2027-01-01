import EPIEllipticBothProfiles
import EPIMixedTwoInputs

/-! Apply the median construction to the actual elliptic data of a mixed divisor. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology

variable {v : Ten → K × K} {f s : Bin K}
variable {X : Actual v fast f} {Y : Actual v slow s}
variable {D : Div} {P : Powers} {z : ℚ}
variable {m : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten}

open EPI.Elliptic

theorem SlowData.counts (a : SlowData D P z) :
    ((↑(P.b.toNat-1:ℕ):ℤ)+1 = P.b) ∧
    pair (residual D P) slow = P.b-P.a-(-pair D slow) ∧
    EPI.Elliptic.loss P.a (-pair D slow) (P.b.toNat-1+1) z = slowNeed D P z := by
  have b := a.contact.right
  have m : P.b.toNat - 1 + 1 = P.b.toNat := by omega
  refine ⟨by omega,(a.contact.pairs D).2.1,?_⟩
  rw [m,EPI.Elliptic.loss,Int.toNat_of_nonneg (by omega)]
  simp only [slowNeed,slowLoss,sub_eq_add_neg,mul_neg]

theorem SlowData.tests (a : SlowData D P z) :
    Tests P.a (-pair D slow) (P.b.toNat-1) z := by
  obtain ⟨h,k,l⟩ := a.counts
  refine ⟨by linarith [a.contact.lower],a.contact.upper.le,?_,?_,?_⟩
  · rw [show (↑(P.b.toNat-1:ℕ):ℝ)+1 = P.b by exact_mod_cast h,mul_comm]
    exact a.contact.gap
  · rw [l]; exact a.loss.1
  · rw [h,l,← k]
    exact sub_nonneg.mp a.top.1

theorem SlowData.profiles (a : SlowData D P z) :
    SquarePair P.a (-pair D slow) (P.b.toNat-1) z := a.tests.squares

end
end EPI.Incidence.Coble.SmoothingWithArcs
