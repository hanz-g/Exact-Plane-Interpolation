import EPIPaperICommonApplicationIndependentSlow

/-! The slow comparison and the fast construction can be made independently, with eventual bounds taken on different cones. No coupling of the two choices of row remains. -/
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


def MarkedRows.slowMatches : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    A.SlowMatch D (EPI.Mixed.select D m).b.toNat)
    EPI.Tail.r (fun _ => 1)

def MarkedRows.fastMatches : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    A.FastMatch D (EPI.Mixed.select D m) (EPI.Mixed.speed D m))
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.separate_matches
    (d : LineBundleClass.mk (conormalBundle A.G.cartier) ≠ LineBundleClass.mk A.traceLine)
    (e : A.slowMatches) (g : A.fastMatches) : A.scalarTests := by
  apply cone_of_sequences
  intro D m w
  filter_upwards [pull_cone e w,pull_cone g w,pull_cone full_interval w] with j a b r
  exact fun u p => A.match_scalars p r d (a u p) (b u p)

end
end EPI.Incidence.Coble.TwoWeights.Applications
