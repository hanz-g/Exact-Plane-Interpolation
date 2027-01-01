import EPIPaperICommonApplicationSlowTraceLine

/-! At the actual crossing the second projection is canonical with the same quotient point for every nonsplit slow row. -/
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


theorem MarkedRows.elementary_slow
    (b : LineBundleClass.mk (conormalBundle A.G.cartier) ≠ LineBundleClass.mk A.traceLine)
    (N : A.G.rows) (n : A.G.cls N ≠ 0) :
    let T := ExtRow.pointRow A.traceCartier
    ∃! l : N.E ⟶ T.E, N.i ≫ l = T.i ∧
      ∃! u : conormal A.G.ideal ⟶ ExtRow.pointQuotient A.traceCartier, u ≠ 0 ∧
        l ≫ T.p = N.p ≫ u ∧ N.Same (T.along u) := by
  let _ := A.integralS
  let _ := A.smoothS
  let _ := Disk.curve_proper A.G
  obtain ⟨con,_⟩ := A.slow_data
  obtain ⟨_,h⟩ := A.genusS
  have d := A.trace_degrees
  exact @ExtRow.point_model K _ A.G.ideal.subscheme (overClosed K A.G.ideal)
    (Disk.curve_proper A.G) A.smoothS con h (conormalBundle A.G.cartier) _ A.traceCartier
    (d.1.trans d.2.symm) b N (fun k => n ((classify_conormal A.G.cartier).2.2 N |>.mpr k))

end
end EPI.Incidence.Coble.TwoWeights.Applications
