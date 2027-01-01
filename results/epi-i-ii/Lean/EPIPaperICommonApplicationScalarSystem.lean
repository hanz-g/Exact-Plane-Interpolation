import EPIPaperICommonApplicationScalarFrame

/-! The square map on the actual marked slow curve consists only of scalar Taylor coefficients and a constant translation. -/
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

variable {A} {N : A.G.rows} (c : A.ScalarFrame N D)


def MarkedRows.ScalarFrame.matrix (n : ℕ) (l : ℕ → ℤ) :=
  BinaryFrame.system (M:=conormalBundle A.G.cartier) (L:=A.twistSlow D)
    c.t c.B c.b A.traceCartier c.p c.f n (EPI.Elliptic.Scalar.weights n l)

theorem MarkedRows.twist_degree (A : MarkedRows v f s) (q : Nonnegative D) :
    (A.twistSlow D).eulerDegree K = -(EPI.Mixed.numbers D).x := by
  let _ := A.integralS
  rw [twistSlow,Lattice.degree_marked A.i A.G Lattice.slow_nonneg q]
  exact (neg_neg (Coble.pair D slow)).symm

theorem MarkedRows.ScalarFrame.bijective (q : Nonnegative D) {l : ℕ → ℤ}
    (b : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l)
    (h : Function.Injective (c.matrix n l)) : Function.Bijective (c.matrix n l) := by
  let _ := A.integralS
  let _ := A.smoothS
  let _ := Disk.curve_proper A.G
  obtain ⟨P⟩ := rational_trace A.meet
  have d := A.trace_degrees
  exact BinaryFrame.square_bijective (G:=c.matrix n l) P.base A.genusS d.2 d.1 (A.twist_degree q) b h

end
end EPI.Incidence.Coble.TwoWeights.Applications
