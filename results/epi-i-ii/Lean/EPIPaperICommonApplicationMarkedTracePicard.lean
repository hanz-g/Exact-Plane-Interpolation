import EPIPaperICommonApplicationAuxiliaryMark

/-! The fast divisor cuts the same trace line on the slow curve, and signed classes restrict to the original twists. -/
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
open ActualSecondGeometry
open ModifiedCentre (gentleStrict)
open Thickness (baseMap diskMap SmoothingData)
open CurveEuler (curveMap)
open SpecialUnion (oldIdeal gentleJoin)
open SectionCurve (SamePair)
open EPI.ActualNormalConnecting (conormalBundle)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff)
open Lift
open LineBundleClass

theorem MarkedRows.trace_picard :
    LineBundleClass.pullback A.G.ideal.subschemeι (Lattice.signed A.i fast) = LineBundleClass.mk A.traceLine := by
  have h := A.C.cartier.pullback_mk_toInvertibleSheaf (g:=A.G.ideal.subschemeι) A.traceCartier
  rw [Lattice.signed_of_nonneg A.i Lattice.fast_nonneg,← Lattice.equation_class A.i A.C,
    SectionCurve.divisor,MarkedRows.traceLine,← inv_mk]
  exact (LineBundleClass.pullback_inv A.G.ideal.subschemeι _).trans (congrArg Inv.inv h)

theorem MarkedRows.twist_picard (p : Nonnegative D) :
    LineBundleClass.pullback A.G.ideal.subschemeι (Lattice.signed A.i D) = LineBundleClass.mk (A.twistSlow D) := by
  rw [Lattice.signed_of_nonneg A.i p,← Lattice.marked_class A.i D]
  exact LineBundleClass.pullback_mk A.G.ideal.subschemeι _

end
end EPI.Incidence.Coble.TwoWeights.Applications
