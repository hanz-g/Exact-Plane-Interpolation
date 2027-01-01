import EPIPaperICommonApplicationRecoverSlow
import EPIEllipticExtensionPointModel

/-! The auxiliary Cartier line is the actual intersection with the other component and has the same degree as the conormal. -/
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


theorem MarkedRows.traceCartier : (traceIdeal A.G A.C.ideal).IsEffectiveCartier := by
  let _ := A.integralS
  let _ := A.smoothS
  exact Lattice.trace_cartier A.meet.symm

abbrev MarkedRows.traceLine := A.traceCartier.toInvertibleSheaf.dual

theorem MarkedRows.trace_degrees :
    (conormalBundle A.G.cartier).eulerDegree K = 1 ∧ A.traceLine.eulerDegree K = 1 := by
  let _ := A.integralS
  let _ := A.smoothS
  let _ := Disk.curve_proper A.G
  let X := A.G.ideal.subscheme
  have : RelativeDimensionLE 1 (X ↘ Spec (.of K)) :=
    (relativeDimensionLE_iff_of_field _).mpr
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of K)) (n:=1)).le
  have := finiteDimensional_cohomology_zero_trivial_of_universallyClosed K X
  obtain ⟨_,h⟩ := A.genusS
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    .of_finrank_eq_succ (n:=0) h
  constructor
  · rw [Lattice.conormal A.i A.G Lattice.slow_nonneg]
    have e : Coble.norm slow = -1 := congrArg (fun x => x.2.1) FastCurve.numbers.2.2
    omega
  rw [MarkedRows.traceLine,InvertibleSheaf.eulerDegree_dual,
      Lattice.trace_degree A.i _ Lattice.slow_nonneg Lattice.fast_nonneg,
      Coble.commute slow,FastCurve.numbers.1,neg_neg]

end
end EPI.Incidence.Coble.TwoWeights.Applications
