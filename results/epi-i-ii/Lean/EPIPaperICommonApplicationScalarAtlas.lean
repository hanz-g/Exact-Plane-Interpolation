import EPIPaperICommonApplicationScalarTests
import EPIPaperIScalarLiftAtlas

/-! For the nonsplit slow extension, every scalar test at slope one is legitimate. Neither the extension nor any lift of a quotient vector enters that test. -/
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


abbrev MarkedRows.ThreeLines (D : Div) :=
  LineAtlas K (traceIdeal A.G A.C.ideal) A.traceLine (conormalBundle A.G.cartier) (A.twistSlow D)

theorem MarkedRows.lift_lines
    (d : LineBundleClass.mk (conormalBundle A.G.cartier) ≠ LineBundleClass.mk A.traceLine)
    (N : A.G.rows) (r : A.G.cls N ≠ 0) (c : A.ThreeLines D) :
    ∃ y : A.ScalarFrame N D, y.t = c.t ∧ ∀ (n : ℕ) (l : ℕ → ℤ),
      Function.Injective (c.matrix n l) → Function.Injective (y.matrix n l) := by
  let _ := Disk.curve_proper A.G
  have : QuasiSeparatedSpace A.G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.G.ideal.subscheme ↘ Spec (.of K))
  obtain ⟨P⟩ := rational_trace A.meet
  obtain ⟨g,⟨a,⟨u,⟨q,h,_⟩,_⟩⟩,_⟩ := A.elementary_slow d N r
  obtain ⟨B,b,p,e⟩ := LineAtlas.adapt (M:=conormalBundle A.G.cartier) N.short c
  have m := BinaryFrame.slope_ne (M:=conormalBundle A.G.cartier) (L:=A.twistSlow D)
    c.t B b A.traceCartier p g P u q h
  refine ⟨⟨c.t,B,b,p,g,a⟩,rfl,fun n l j => ?_⟩
  apply BinaryFrame.scalar_normalize (M:=conormalBundle A.G.cartier) (L:=A.twistSlow D)
    c.t B b p m
  rw [e]
  exact j

end
end EPI.Incidence.Coble.TwoWeights.Applications
