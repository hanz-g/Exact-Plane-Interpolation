import EPIEllipticOriginalPoint

/-! Assume period order two on a two-gon. The required ramification is exactly half the theta denominator. -/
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


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

open EPI.Incidence.Coble.MarkedMeet
variable {u : Fin 2 → K}

open scoped LaurentSeries
variable {q : PowerSeries K} {d : ℕ} {l : ℕ → ℤ}

def degreeCover (D : Div) (n : ℕ) := 4*((n:ℤ)-2*(EPI.Mixed.numbers D).x).toNat*n

def DoubleZero (q : PowerSeries K) : Prop := ∃ V : PowerSeries K, IsUnit V ∧ q = PowerSeries.X^2 * V

theorem height_pos (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) :
    0 < (n:ℤ)-2*(EPI.Mixed.numbers D).x := by
  have := b.positive 0 (by omega)
  have := b.positive n le_rfl
  have e := b.comp 0 (by omega)
  rw [Nat.sub_zero] at e
  omega

theorem two_gon_cover [CharZero K] [IsAlgClosed K] (a : DoubleZero q)
    (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) (p : 0 < n) :
    Nonempty (BaseParameter K q (degreeCover D n)) := by
  have h := height_pos b
  have r : 0 < ((n:ℤ)-2*(EPI.Mixed.numbers D).x).toNat := by omega
  apply monomial_period (d:=2) (by decide) _ _ a
  · unfold degreeCover
    positivity
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _

theorem BaseParameter.theta_value (t : BaseParameter K q (degreeCover D n))
    (b : EPI.Elliptic.Balanced n (n-2*(EPI.Mixed.numbers D).x) l) :
    t.φ (genericMap K q) = algebraMap (LaurentSeries K) (ClosureSeries K)
      ((EPI.Elliptic.parameter K).val ^ (4*((n:ℤ)-2*(EPI.Mixed.numbers D).x)*n)) := by
  have e : (degreeCover D n : ℤ) = 4*((n:ℤ)-2*(EPI.Mixed.numbers D).x)*n := by
    rw [degreeCover,Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg (height_pos b).le]
    norm_num
  rw [t.commutes,t.period,map_pow,← e,zpow_natCast]
  rfl

end
end EPI.Incidence.Coble.SmoothingWithArcs
