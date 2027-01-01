import EPIPaperIScalarShortestJet
import EPIPaperICommonApplicationFiniteNine

/-! A balanced scalar test forces the conormal and trace lines to differ. This avoids a separate noncoincidence hypothesis on the original Coble curve. -/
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


theorem MarkedRows.neq_of_test (q : Nonnegative D) (b : 0 ≤ (EPI.Mixed.numbers D).x)
    (c : A.ThreeLines D) {l : ℕ → ℤ}
    (w : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l)
    (k : Function.Injective (c.matrix n l)) :
    LineBundleClass.mk (conormalBundle A.G.cartier) ≠ LineBundleClass.mk A.traceLine := by
  intro e
  obtain ⟨j⟩ := LineBundleClass.mk_eq_mk_iff.mp e.symm
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have : QuasiSeparatedSpace A.G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.G.ideal.subscheme ↘ Spec (.of K))
  obtain ⟨p⟩ := rational_trace A.meet
  have h := w.comp 0 (by omega)
  have g := w.positive 0 (by omega)
  have f := w.positive (n-0) (by omega)
  have a := A.trace_degrees
  have y := BinaryFrame.scalar_rank (m:=n) p.base A.genusS a.2 a.1 (A.twist_degree q)
    (by omega) (Fin.last n)
  have : Module.Finite K Γ((scalarLine A.traceLine (conormalBundle A.G.cartier)
      (A.twistSlow D) n (Fin.last n).val).obj,⊤) :=
    Module.finite_of_finrank_pos (by omega)
  have b₁ := LinearMap.ker_eq_bot.mpr k
  have b₂ : Module.Finite K (LinearMap.ker (c.matrix n l)) := by rw [b₁];infer_instance
  have z := c.nullity j w.gentle.stair
  rw [b₁,finrank_bot] at z
  omega

end
end EPI.Incidence.Coble.TwoWeights.Applications
