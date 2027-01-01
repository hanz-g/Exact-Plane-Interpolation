import EPIPaperIScalarDegreeOnePoint
import EPIPaperICommonApplicationTransportConormal

/-! The residual degree-one line has a scheme-theoretic rational mark on the actual slow curve. It is defined before choosing the cubic coordinates. -/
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

abbrev MarkedRows.residualLine (D : Div) :=
  scalarLine A.traceLine (conormalBundle A.G.cartier) (A.twistSlow D)
    ((EPI.Mixed.numbers D).x.toNat+1) 1

structure MarkedRows.Auxiliary (D : Div) where
  s : Γ((A.residualLine D).obj,⊤)
  nz : s ≠ 0
  r : RationalSection K ((A.residualLine D).zeroIdealSheaf s)
  zero : r.x (IsLocalRing.closedPoint K) ∉ (A.residualLine D).obj.nonvanishingLocus s

theorem MarkedRows.residual_degree (pos : Nonnegative D) (nx : 0 ≤ (EPI.Mixed.numbers D).x) :
    (A.residualLine D).eulerDegree K = 1 := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have t := A.trace_degrees
  have hl : (A.twistSlow D).eulerDegree K = -((EPI.Mixed.numbers D).x.toNat:ℤ) := by
    rw [Int.toNat_of_nonneg nx,A.twist_degree pos]
  have j := BinaryFrame.scalar_degree (m:=(EPI.Mixed.numbers D).x.toNat+1)
    t.2 t.1 hl ⟨1,by omega⟩
  exact j.trans (by omega)

theorem MarkedRows.auxiliary (pos : Nonnegative D) (nx : 0 ≤ (EPI.Mixed.numbers D).x) :
    Nonempty (A.Auxiliary D) := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  obtain ⟨p⟩ := rational_trace A.meet
  have deg := A.residual_degree pos nx
  obtain ⟨s,n⟩ := degree_one_nonzero p.base A.genusS deg
  obtain ⟨r,k⟩ := degree_one_point deg n
  exact ⟨⟨s,n,r,k⟩⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
