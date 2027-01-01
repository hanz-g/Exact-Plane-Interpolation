import EPIPaperICommonApplicationAuxiliaryMark
import EPIPaperILabelTransport
import EPIPaperISectionCurveRigid

/-! The residual point Q is intrinsic. Changing the nonzero section or the chosen identification with the ground point leaves its actual morphism unchanged. -/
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

variable {A}

theorem MarkedRows.Auxiliary.unique (p q : A.Auxiliary D)
    (pos : Nonnegative D) (nx : 0 ≤ (EPI.Mixed.numbers D).x) :
    p.r.x = q.r.x := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have d := line_rank p.r.base A.genusS (A.residualLine D) (A.residual_degree pos nx) (by decide)
  have r : Module.finrank K Γ((A.residualLine D).obj,⊤) = 1 := by omega
  have u := SectionCurve.rigid (A.residualLine D) r p.nz q.nz
  have := q.r.x.isClosedImmersion_of_comp_eq_id q.r.base
  exact OldNodes.section_eq p.r.base q.r.base (p.r.cut.symm.trans (u.trans q.r.cut))

theorem MarkedRows.trace_unique (p q : RationalSection K (traceIdeal A.G A.C.ideal)) :
    p.x = q.x := by
  let _ := Disk.curve_proper A.G
  have := q.x.isClosedImmersion_of_comp_eq_id q.base
  exact OldNodes.section_eq p.base q.base (p.cut.symm.trans q.cut)

end
end EPI.Incidence.Coble.TwoWeights.Applications
