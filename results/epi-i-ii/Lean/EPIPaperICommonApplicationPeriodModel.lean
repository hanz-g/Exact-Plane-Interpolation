import EPIPaperIScalarWeierstrassMarks

/-! The selected crossing gives a nonidentity orbit, independently of the smooth point used to choose the local parameter. -/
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


def MarkedRows.PeriodReads (c : A.ThreeLines D) (S : Type*) [Field S]
    [Algebra K S] [Algebra (LaurentSeries F) S] (u : Torus F D) (n : ℕ) : Prop :=
  c.PeriodModel S (EPI.Mixed.numbers D).x.toNat
    (scalarPeriod F D n) (u.root^2) (unitMap (includePS F) u.line)

theorem MarkedRows.period_plane [Algebra K S] (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (c : A.ThreeLines D) {u : Torus F D} {l : ℕ → ℤ}
    (e : A.PeriodReads c S u n) (w : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l) :
    A.PlaneReads c S u n := by
  apply LineAtlas.PeriodModel.plane e
  exact marked_off u (step_pos w (by have := w.height;omega))

end
end EPI.Incidence.Coble.TwoWeights.Applications
