import EPIPaperIScalarFiniteAtlas

/-! For the actual slow lines of degree N a comparison of the first N + floor(n/2) coefficients suffices. Numerical hypotheses come entirely from the square profile and the marked degree calculation. -/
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


def MarkedRows.FiniteReads (c : A.ThreeLines D) (S : Type*) [Field S]
    [Algebra (LaurentSeries F) S] (u : Torus F D) (n : ℕ) : Prop :=
  c.FiniteMatch S (scalarPeriod F D n) (u.root^2) (scalarFactor u n) n (scalarDegree D n)

theorem MarkedRows.finite_test (q : Nonnegative D) (x : 0 ≤ (EPI.Mixed.numbers D).x)
    (c : A.ThreeLines D) (p : c.Simple) {u : Torus F D} {l : ℕ → ℤ}
    (e : A.FiniteReads c S u n) (k : Vanishing u n l)
    (w : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l) :
    Function.Injective (c.matrix n l) := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have : QuasiSeparatedSpace A.G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.G.ideal.subscheme ↘ Spec (.of K))
  have d := (Binary.scalar_degree w).2
  apply c.matrix_finite A.traceCartier p e d _ _ _ w k
  · have := w.comp 0 (by omega)
    have := w.positive 0 (by omega)
    have := w.positive (n-0) (by omega)
    omega
  · rw [Lattice.trace_degree A.i _ Lattice.slow_nonneg Lattice.fast_nonneg,
        Coble.commute slow,FastCurve.numbers.1]
  intro i
  have a := A.trace_degrees
  rw [BinaryFrame.scalar_degree a.2 a.1 (A.twist_degree q)]
  omega

end
end EPI.Incidence.Coble.TwoWeights.Applications
