import EPIPaperICommonApplicationBothPeriods

/-! For either square, carry the same balanced lengths through all five scalar comparisons -/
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



theorem MarkedRows.finite_from_cubic (q : Nonnegative D)
    (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (c : A.ThreeLines D) (p : c.Simple) {u : Torus F D} {l : ℕ → ℤ}
    (e : A.CubicBridge c S u n) (w : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l) :
    A.FiniteReads c S u n :=
  A.low_bridge q x c p (A.eleven_bridge q x c p (A.plane_bridge x c p
    (A.period_bridge x c (A.cubic_bridge q x c p e w) w) w) w) w

theorem MarkedRows.real_slow_match (q : Nonnegative D) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (d : A.SingleModel D) (y : RangeData D m a (n+1) w) :
    A.SlowMatch D (n+1) := by
  obtain ⟨c,b,F,f₀,f₁,S,s₀,s₁,s₂,s₃,u,e⟩ := d
  have j := (y.powers (by omega)).2
  have l := y.profile.squares
  obtain ⟨u',h₀⟩ := A.with_step c e (step_pos l.small (by omega))
  obtain ⟨t',h₁⟩ := A.with_step c e (step_pos l.large (by omega))
  have t : A.CubicBridge c S t' (n+1) := by
    unfold CubicBridge CubicReads scalarPeriod
    simpa only [LineAtlas.Carries,Nat.cast_add_one] using h₁
  exact ⟨c,n,rfl,b,F,f₀,f₁,S,s₀,s₁,u',t',A.finite_from_cubic q x c b h₀ l.small,
    A.finite_from_cubic q x c b t (by simpa only [Nat.cast_add_one] using l.large)⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
