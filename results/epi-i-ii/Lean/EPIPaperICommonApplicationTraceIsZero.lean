import EPIPaperICommonApplicationUniqueAuxiliary

/-! Every nonzero section of the degree-one trace line cuts out the prescribed meeting ideal, as a subscheme. -/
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

theorem MarkedRows.trace_zero {z : Γ(A.traceLine.obj,⊤)} (hz : z ≠ 0) :
    A.traceLine.zeroIdealSheaf z = traceIdeal A.G A.C.ideal := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  obtain ⟨p⟩ := rational_trace A.meet
  have d := line_rank p.base A.genusS A.traceLine A.trace_degrees.2 (by decide)
  have r : Module.finrank K Γ(A.traceLine.obj,⊤) = 1 := by omega
  obtain ⟨s,n,e⟩ := (A.traceLine.exists_ne_zero_zeroIdealSheaf_eq_iff
    (traceIdeal A.G A.C.ideal)).mpr
    ⟨A.traceCartier,by rw [MarkedRows.traceLine,← LineBundleClass.inv_mk,inv_inv]⟩
  exact (SectionCurve.rigid A.traceLine r hz n).trans e

end
end EPI.Incidence.Coble.TwoWeights.Applications
