import EPIPaperIScalarPlaneSections

/-! On the actual slow component, the normalized marked equation supplies the whole period model. The integrality and smoothness hypotheses come from the selected common family. -/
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

attribute [local instance] laurentRank
open scoped Valued


def MarkedRows.CubicReads (c : A.ThreeLines D) (S : Type*) [Field S]
    [Algebra K S] [Algebra (LaurentSeries F) S] (u : Torus F D) (n : ℕ) : Prop :=
  ∃ h : ‖(scalarPeriod F D n : LaurentSeries F)‖ < 1,
    Nonempty (c.EquationData S (EPI.Mixed.numbers D).x.toNat h (u.root^2) (unitMap (includePS F) u.line))

theorem MarkedRows.cubic_period [Algebra K S] (q : Nonnegative D) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (c : A.ThreeLines D) (p : c.Simple) {u : Torus F D} {l : ℕ → ℤ}
    (e : A.CubicReads c S u n) (w : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l) :
    A.PeriodReads c S u n := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have : QuasiSeparatedSpace A.G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.G.ideal.subscheme ↘ Spec (.of K))
  obtain ⟨g⟩ := rational_trace A.meet
  obtain ⟨_,⟨m⟩⟩ := e
  have t := A.trace_degrees
  exact m.realize g.base A.genusS A.traceCartier p
    (by rw [Lattice.trace_degree A.i _ Lattice.slow_nonneg Lattice.fast_nonneg,
      Coble.commute slow,FastCurve.numbers.1]) t.2 t.1 (by rw [A.twist_degree q];omega)
    (marked_off u (step_pos w (by have := w.height; omega)))

end
end EPI.Incidence.Coble.TwoWeights.Applications
