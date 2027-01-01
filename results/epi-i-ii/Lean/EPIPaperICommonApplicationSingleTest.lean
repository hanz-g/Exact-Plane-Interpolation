import EPIPaperICommonApplicationForcedDistinct

/-! The smaller finite comparison forces the two degree-one lines to be distinct. No extra input about the position of the conormal is necessary. -/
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


theorem MarkedRows.neq_of_match (q : Prepared v D m P z) (j : FullInterval D m)
    (h : A.SlowMatch D P.b.toNat) :
    LineBundleClass.mk (conormalBundle A.G.cartier) ≠ LineBundleClass.mk A.traceLine := by
  obtain ⟨c,n,e,b,F,f₀,f₁,S,s₀,s₁,u,t,y₀,_⟩ := h
  have y : RangeData D m P.a (n+1) z := by rw [← e];exact q.range
  have l := y.profile.squares.small
  exact A.neq_of_test q.basic j.1 c l
    (A.finite_test q.basic j.1 c b y₀ (both_scalar y j u t).1 l)

theorem MarkedRows.matched_scalars (q : Prepared v D m P z) (j : FullInterval D m)
    (h : A.SlowMatch D P.b.toNat) (g : A.FastMatch D P z) : A.scalarData D P z :=
  A.match_scalars q j (A.neq_of_match q j h) h g

theorem MarkedRows.matches (e : A.slowMatches) (g : A.fastMatches) : A.scalarTests := by
  apply cone_of_sequences
  intro D m w
  filter_upwards [pull_cone e w,pull_cone g w,pull_cone full_interval w] with j a b r
  exact fun u p => A.matched_scalars p r (a u p) (b u p)

end
end EPI.Incidence.Coble.TwoWeights.Applications
