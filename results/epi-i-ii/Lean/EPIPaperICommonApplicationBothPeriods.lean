import EPIPaperICommonApplicationOnePeriod

/-! One marked plane equation over an algebraic closure of the Laurent field works for both powers. It is independent of the chosen speed and the power indices. -/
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


def MarkedRows.SingleModel (D : Div) : Prop :=
  ∃ c : A.ThreeLines D, c.Simple ∧
    ∃ (F : Type u) (_ : Field F) (_ : CharZero F) (S : Type u) (_ : Field S)
      (_ : Algebra (LaurentSeries F) S) (_ : Algebra.IsAlgebraic (LaurentSeries F) S)
      (_ : IsAlgClosed S) (u : Torus F D), A.WithParameter c S u

theorem MarkedRows.both_periods (q : Prepared v D m P z) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (e : A.SingleModel D) : A.CubicMatch D P.b.toNat := by
  obtain ⟨c,b,F,f₀,f₁,S,s₀,s₁,s₂,s₃,u,d⟩ := e
  have j := (q.range.powers (by omega)).2
  obtain ⟨n,h⟩ : ∃ n, P.b.toNat = n+1 := ⟨P.b.toNat-1,by omega⟩
  have y : RangeData D m P.a (n+1) z := by rw [← h];exact q.range
  have l := y.profile.squares
  have r := l.small.height
  have s := l.large.height
  obtain ⟨u',h₀⟩ := A.with_step c d (step_pos l.small (by omega))
  obtain ⟨t',h₁⟩ := A.with_step c d (step_pos l.large (by omega))
  refine ⟨c,n,h,b,F,f₀,f₁,S,s₀,s₁,u',t',h₀,?_⟩
  unfold CubicBridge CubicReads scalarPeriod
  simpa only [LineAtlas.Carries,Nat.cast_add_one] using h₁

end
end EPI.Incidence.Coble.TwoWeights.Applications
