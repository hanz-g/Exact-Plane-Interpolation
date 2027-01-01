import EPIPaperICommonEffectiveTraceBoth093
import EPIPaperIActualOriginalFiniteSingleModelPeriods
import EPIPaperICommonApplicationForcedDistinct
import EPIPaperICommonApplicationThreeLines
import EPIEllipticTatePair

/-! I, §10.1. Lift to arbitrary precision before truncation to the final jet order. -/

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

section
/-! Use as much precision as needed for the multiplication test and then truncate. -/
/-- One may compute more terms than required by the last scalar jet.
Thus the multiplication lemma needs no lower bound on n/2. -/
theorem MarkedRows.low_arbitrary [Algebra K S] (q : Nonnegative D)
    (x : 0 ≤ (EPI.Mixed.numbers D).x) (hn : 0 < n) (g : 3 ≤ scalarDegree D n)
    (c : A.ThreeLines D) (p : c.Simple) {u : Torus F D} {l : ℕ → ℤ}
    (e : A.ElevenReads c S u n) (w : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l) :
    A.FiniteReads c S u n := by
  let _ := Disk.curve_proper A.G
  let _ := A.integralS
  let _ := A.smoothS
  have : QuasiSeparatedSpace A.G.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.G.ideal.subscheme ↘ Spec (.of K))
  obtain ⟨b⟩ := rational_trace A.meet
  have H := (Binary.scalar_degree w).2
  have j : (EPI.Mixed.numbers D).x.toNat + scalarDegree D n = n := by omega
  have t := A.trace_degrees
  have d : A.traceCartier.toInvertibleSheaf.eulerDegree K = -1 := by
    rw [Lattice.trace_degree A.i _ Lattice.slow_nonneg Lattice.fast_nonneg,
      Coble.commute slow,FastCurve.numbers.1]
  have r := small_nome F (step_pos w hn)
  let N := scalarDegree D n
  let m := Scalar.precision n N
  have k := c.eleven_low b.base A.genusS A.traceCartier p d t.2 t.1
    (by rw [A.twist_degree q]; omega) r e (m+N+5)
  have y := c.low_suffices b.base A.genusS A.traceCartier p d t.2 t.1
    (by rw [A.twist_degree q]; omega) r g (by unfold N; omega) k
  rw [j] at y
  obtain ⟨φ,o,z,g₀,r₀,a₀,b₀,h⟩ := y
  refine ⟨φ,o,z,g₀,r₀,a₀,b₀,fun i s => ?_⟩
  obtain ⟨a,v,w⟩ := h i s
  exact ⟨a,v,(pow_dvd_pow _ (show m ≤ m+N+5 by omega)).trans w⟩
end

section
/-! Recover the scalar comparison from the original cubic with no asymptotic threshold. -/
/-- Direct comparison for a specified degree. The only nonnegativity
used here concerns the exponent in the original chart for the line L. -/
theorem MarkedRows.cubic_arbitrary (q : Nonnegative D)
    (x : 0 ≤ (EPI.Mixed.numbers D).x) (hn : 0 < n) (g : 3 ≤ scalarDegree D n)
    (c : A.ThreeLines D) (p : c.Simple) {u : Torus F D} {l : ℕ → ℤ}
    (e : A.CubicBridge c S u n) (w : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l) :
    A.FiniteReads c S u n := by
  obtain ⟨α,h,⟨t⟩⟩ := e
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
  have k := t.realize b.base A.genusS A.traceCartier p d r.2 r.1
    (by rw [A.twist_degree q]; omega) f
  refine A.low_arbitrary (S:=S) q x hn g c p ?_ w
  apply LineAtlas.plane_eleven b.base A.genusS A.traceCartier p d r.2 r.1 h
  · rw [MarkedRows.traceLine,← LineBundleClass.inv_mk,inv_mul_cancel]
  · rw [torus_label u x (Binary.scalar_degree w).2]
    exact LineAtlas.PeriodModel.plane k f
end

section
/-! Automatic requirements of the geometric comparison for both degrees. -/
theorem range_effective (e : EffectiveInput a (EPI.Mixed.numbers D).x n w) :
    RangeData D (20*((n:ℝ)+1)) a (n+1) w := by
  refine ⟨?_,e.pos,e.speed,?_,e.low,?_⟩
  · rw [Nat.cast_add_one]
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  · rw [Nat.cast_add_one]; exact e.gap
  · rw [Nat.cast_add_one]; exact e.high

theorem degrees_effective (e : EffectiveInput a (EPI.Mixed.numbers D).x n w)
    (x : 0 ≤ (EPI.Mixed.numbers D).x) :
    3 ≤ scalarDegree D n ∧ 3 ≤ scalarDegree D (n+1) := by
  have := e.degree
  unfold scalarDegree
  omega
end

section
/-! Both original slow ranks, including every nonsplit extension. -/
/-- The two determinants give the geometric ranks for the actual
extension, including its leading quotient, at every nonnegative x. -/
theorem MarkedRows.effective_on_row (q : Nonnegative D)
    (e : EffectiveInput a (EPI.Mixed.numbers D).x n w) (x : 0 ≤ (EPI.Mixed.numbers D).x)
    (o : EPI.Elliptic.Both D a n w)
    (t : A.SingleModel D) (N : A.G.rows) (r : A.G.cls N ≠ 0) :
    EllipticConclusion A.i N D A.C a (n+1) w := by
  obtain ⟨c,b,F,f₀,f₁,S,s₀,s₁,s₂,s₃,u,d⟩ := t
  have p := e.tests.squares
  have g : Balanced (n+1) (((n+1:ℕ):ℤ)-2*(EPI.Mixed.numbers D).x)
      (EPI.Elliptic.higher a (EPI.Mixed.numbers D).x n w) := by
    simpa only [Nat.cast_add_one] using p.large
  obtain ⟨i,h⟩ := A.with_step c d (step_pos p.small e.b)
  obtain ⟨j,l⟩ := A.with_step c d (step_pos g (by omega))
  have m := scalar_vanish i p.small e.b (o.units e.tests e.b (i.data n)).1
  have v : Vanishing j (n+1) (EPI.Elliptic.higher a (EPI.Mixed.numbers D).x n w) := by
    apply scalar_vanish j g (by omega)
    simpa only [large,UnitTest,Torus.data,Nat.cast_add_one] using
      (o.units e.tests e.b (j.data n)).2
  obtain ⟨u₀,u₁⟩ := degrees_effective e x
  have t₀ := A.finite_test q x c b (A.cubic_arbitrary q x e.b u₀ c b h p.small) m p.small
  have t₁ := A.finite_test q x c b (A.cubic_arbitrary q x (by omega) u₁ c b l g) v g
  exact A.three_lines q (A.neq_of_test q x c p.small t₀) (range_effective e) c t₀ t₁ N r
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
