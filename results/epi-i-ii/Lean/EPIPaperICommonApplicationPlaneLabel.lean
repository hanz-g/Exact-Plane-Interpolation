import EPIPaperIScalarPlaneCriterion

/-! The residual point of the cubic comparison uses the same degree-zero line for every power. All signs and the changing degree cancel. -/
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

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}



open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type*} [Field F] [CharZero F] {S : Type*} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'

attribute [local instance] laurentRank
open scoped Valued

theorem plane_factor {C : Type*} [Field C] (p y : Cˣ) (x N : ℕ) :
    normalFactor (p^(x+N) / ((-1)^N * y * p^x)) p N = y := by
  rw [normalFactor,inv_div,pow_add,div_eq_iff_eq_mul,div_eq_iff_eq_mul,
    ← neg_one_mul (p⁻¹),mul_pow,inv_pow]
  calc
    _ = y * (-1)^N * p^x * ((p^N)⁻¹ * p^N) := by rw [inv_mul_cancel,mul_one];ac_rfl
    _ = _ := by
      change y * (-1)^N * p^x * ((p^N)⁻¹ * p^N) =
        y * ((-1)^N * (p^N)⁻¹) * (p^x * p^N)
      ac_rfl

omit [CharZero F] in
theorem torus_label (u : Torus F D) (x : 0 ≤ (EPI.Mixed.numbers D).x)
    (h : (n:ℤ)-scalarDegree D n = (EPI.Mixed.numbers D).x) :
    normalFactor (scalarFactor u n) (u.root^2) (scalarDegree D n) =
      unitMap (includePS F) u.line := by
  let f := Units.map (includePS F).toMonoidHom
  have t : f (-1) = -1 := by
    apply Units.ext
    change includePS F (-1) = -1
    rw [map_neg,map_one]
  have e : (EPI.Mixed.numbers D).x = ((EPI.Mixed.numbers D).x.toNat : ℤ) := by omega
  have j : (n:ℤ) - (EPI.Mixed.numbers D).x = ↑(scalarDegree D n) := by omega
  have r : f (u.rho n) = (-1)^(scalarDegree D n) * f u.line *
      (u.root^2)^(EPI.Mixed.numbers D).x.toNat := by
    rw [Torus.rho,j,zpow_natCast,map_mul,map_mul,map_pow,t,map_zpow]
    conv_lhs => rhs;rw [e,zpow_natCast]
    rw [Torus.point,map_pow]
    rfl
  have k := plane_factor (u.root^2) (f u.line) (EPI.Mixed.numbers D).x.toNat (scalarDegree D n)
  rw [show (EPI.Mixed.numbers D).x.toNat + scalarDegree D n = n by omega,← r] at k
  exact k

end
end EPI.Incidence.Coble.TwoWeights.Applications
