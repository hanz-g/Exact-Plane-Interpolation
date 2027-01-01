import EPIPaperICommonApplicationSlowElementary
import EPIPaperIScalarWeightedBounds
import EPIPaperIScalarSquare
import EPIPaperIScalarRealCost
import EPIPaperICommonGermEllipticConclusion

/-! One elementary modification and one frame for both original degrees on the slow component. -/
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


abbrev MarkedRows.twistSlow (D : Div) := onCurve A.G (markedLine (separate A.i) D)

structure MarkedRows.ScalarFrame (N : A.G.rows) (D : Div) where
  t : AtTrace (K:=K) (traceIdeal A.G A.C.ideal) K
  B : BinaryFrame.Chart N.i N.p (A.twistSlow D).obj
  b : t.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ B.domain
  p : LineFrame A.traceLine.obj B.domain
  f : N.E ⟶ A.traceLine.obj
  w : N.i ≫ f = (ExtRow.pointRow A.traceCartier).i

theorem MarkedRows.scalar_frame
    (d : LineBundleClass.mk (conormalBundle A.G.cartier) ≠ LineBundleClass.mk A.traceLine)
    (N : A.G.rows) (l : A.G.cls N ≠ 0)
    (t : AtTrace (K:=K) (traceIdeal A.G A.C.ideal) K) (D : Div) :
    ∃ c : A.ScalarFrame N D, c.t = t := by
  obtain ⟨f,⟨h,_⟩,_⟩ := A.elementary_slow d N l
  have a : t.g (IsLocalRing.closedPoint (PowerSeries K)) ∈
      (⊤ : A.G.ideal.subscheme.Opens) := trivial
  obtain ⟨_,⟨r,rfl⟩,b,_⟩ := Opens.isBasis_iff_nbhd.mp
    (framed_cover (M:=conormalBundle A.G.cartier) N.short (A.twistSlow D) A.traceLine) a
  exact ⟨⟨t,r.1,b,r.2,f,h⟩,rfl⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
