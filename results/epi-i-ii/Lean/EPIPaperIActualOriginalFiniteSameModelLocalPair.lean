import EPIPaperIActualOriginalFiniteSingleModelPeriods
import EPIPaperIActualOriginalFiniteSelectedDeterminants
import EPIPaperIActualOriginalFiniteSheetsSlow

/-! On the same original marked model, the finite certified determinants and native same-row ranks produce the actual local pair. No FullInterval, Ready, TwoSheets or separate native FastTest conversion. -/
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



open EPI.Incidence.Coble.ActualTail

theorem MarkedRows.actual_finite_local_pair
    {d m : ℕ} {a c : ℤ} {z : ℚ}
    (r : EPI.Tail.Parameters d m a c z)
    (hs : EPI.Tail.Span d m c ∨ EPI.Tail.ShortSpan d m c)
    (hc : EPI.Period.Clean EPI.Incidence.Marked.w d m c)
    (x : 5 ≤ (EPI.Mixed.numbers (((d:ℤ),fun _ => (m:ℤ)):Div)).x)
    (e : A.SingleModel (((d:ℤ),fun _ => (m:ℤ)):Div))
    (g : A.FastMatch (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩ z) :
    LocalPair A.X A.Y (((d:ℤ),fun _ => (m:ℤ)):Div) ⟨a,c⟩ z := by
  let _ := A.integralS
  let _ := A.smoothS
  have q : Nonnegative (((d:ℤ),fun _ => (m:ℤ)):Div) :=
    ⟨Int.natCast_nonneg _,fun _ => Int.natCast_nonneg _⟩
  obtain ⟨rd,B⟩ := actual_parameters_finite_determinants r hs hc
  obtain ⟨N,b,hImage⟩ := A.finite_same_model_ranks (P:=⟨a,c⟩) q rd x B e g
  have sl := actual_parameters_slow_data r
  have hC : 0 ≤ c := by have := r.slowPow; omega
  have hReal : (0:ℝ) ≤ c := by exact_mod_cast hC
  have cap : (c:ℝ) ≤ 0.095*(20*(c:ℝ)) := by linarith only [hReal]
  exact ⟨_,read_jets A.S N (actual_finite_read_slow N sl cap b),hImage⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
