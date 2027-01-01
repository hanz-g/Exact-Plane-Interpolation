import EPIPaperIScalarCompareAtlas

/-! The order-by-order scalar comparison suffices for both strict inequalities on the slow component. It is independent of the extension class and of the speed. -/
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


def MarkedRows.TateReads (c : A.ThreeLines D) (S : Type*) [Field S]
    [Algebra (LaurentSeries F) S] (u : Torus F D) (n : ℕ) : Prop :=
  c.Compared S (scalarPeriod F D n) (u.root^2) (scalarFactor u n) n (scalarDegree D n)

theorem MarkedRows.from_tori (q : Nonnegative D)
    (d : LineBundleClass.mk (conormalBundle A.G.cartier) ≠ LineBundleClass.mk A.traceLine)
    (y : RangeData D m a (n+1) w) (j : FullInterval D m) (c : A.ThreeLines D)
    {u t : Torus F D}
    (e₀ : A.TateReads c S u n) (e₁ : A.TateReads c S t (n+1))
    (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    EllipticConclusion A.i N D A.C a (n+1) w := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  have : QuasiSeparatedSpace A.G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.G.ideal.subscheme ↘ Spec (.of K))
  obtain ⟨k₀,k₁⟩ := both_scalar y j u t
  have l := y.profile.squares
  exact A.three_lines q d y c
    (c.matrix_injective e₀ l.small.gentle.stair k₀)
    (c.matrix_injective e₁ l.large.gentle.stair k₁) N r

end
end EPI.Incidence.Coble.TwoWeights.Applications
