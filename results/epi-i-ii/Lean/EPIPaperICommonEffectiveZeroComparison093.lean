import EPIPaperICommonEffectiveZeroPicard093
import EPIPaperICommonEffectiveQuadratic093

/-! I, §10.1. Balanced jet conditions preserve the two rank tests when x is negative. Distinctness follows from the larger system. -/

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
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff)
open LineBundleClass

section
/-! Balance and a positive row count imply the two degree bounds for any x. -/
theorem MarkedRows.finite_test_signed (q : Nonnegative D) (hn : 0 < n)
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

theorem MarkedRows.neq_of_test_signed (q : Nonnegative D) (hn : 2 ≤ n)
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
  rw [Nat.sub_zero] at h f
  have lo := (w.gentle (show 0 ≤ (2:ℕ) by decide) hn le_rfl).2
  have up := w.gentle.stair 2 hn n le_rfl
  have z := c.nullity j w.gentle.stair
  rw [b₁,finrank_bot] at z
  omega
end

section
/-! The original exponent and the original rows after moving the trace power. -/
theorem MarkedRows.zero_reads (q : Nonnegative D)
    {t : ℕ} (e : -(t:ℤ) = (EPI.Mixed.numbers D).x) (ht : 0 < t) (hn : 0 < n)
    (c : A.zeroFrames D) (p : c.Simple) {u : Torus F D} {l : ℕ → ℤ}
    (eq : c.Carries S 0 (scalarPeriod F D n) (u.root^2) (unitMap (includePS F) u.line))
    (w : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l)
    (j : ((powerLine A.traceLine t).tensorProduct (A.zeroTwist D)).obj ≅ (A.twistSlow D).obj) :
    A.FiniteReads (c.shift j) S u n := by
  obtain ⟨α,h,⟨v⟩⟩ := eq
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have : QuasiSeparatedSpace A.G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.G.ideal.subscheme ↘ Spec (.of K))
  obtain ⟨b⟩ := rational_trace A.meet
  have r := A.trace_degrees
  have d : A.traceCartier.toInvertibleSheaf.eulerDegree K = -1 := by
    rw [Lattice.trace_degree A.i _ Lattice.slow_nonneg Lattice.fast_nonneg,
      Coble.commute slow,FastCurve.numbers.1]
  have f := marked_off u (step_pos w hn)
  have g := A.zero_degree q
  have k := v.realize b.base A.genusS A.traceCartier p d r.2 r.1 (by simpa using g) f
  have m := (Binary.scalar_degree w).2
  refine c.positive_shift b.base A.genusS A.traceCartier p d r.2 r.1 g h j ?_ ?_ _ hn ht (by omega)
  · rw [MarkedRows.traceLine,← LineBundleClass.inv_mk,inv_mul_cancel]
  · rw [torus_label_signed u m]
    exact LineAtlas.PeriodModel.plane k f
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
