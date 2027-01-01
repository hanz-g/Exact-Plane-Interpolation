import EPIPaperICommonApplicationBothPeriods
import EPIPaperICommonApplicationCubicMatch
import EPIPaperICommonApplicationSingleTest

/-! Remove only the cone-eventual Prepared premise from the actual finite two-period
comparison on the same A.ThreeLines and selected powers. -/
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


theorem MarkedRows.finite_both_periods
    (rd : RangeData D m P.a P.b.toNat z) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (e : A.SingleModel D) : A.CubicMatch D P.b.toNat := by
  obtain ⟨c,b,F,f₀,f₁,S,s₀,s₁,s₂,s₃,u,d⟩ := e
  have j := (rd.powers (by omega)).2
  obtain ⟨n,h⟩ : ∃ n, P.b.toNat = n+1 := ⟨P.b.toNat-1,by omega⟩
  have y : RangeData D m P.a (n+1) z := by rw [← h];exact rd
  have l := y.profile.squares
  have r := l.small.height
  have s := l.large.height
  obtain ⟨u',h₀⟩ := A.with_step c d (step_pos l.small (by omega))
  obtain ⟨t',h₁⟩ := A.with_step c d (step_pos l.large (by omega))
  refine ⟨c,n,h,b,F,f₀,f₁,S,s₀,s₁,u',t',h₀,?_⟩
  unfold CubicBridge CubicReads scalarPeriod
  simpa only [LineAtlas.Carries,Nat.cast_add_one] using h₁

theorem MarkedRows.finite_cubic_match (q : Nonnegative D)
    (r : RangeData D m P.a P.b.toNat z) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (e : A.CubicMatch D P.b.toNat) : A.PeriodMatch D P.b.toNat := by
  obtain ⟨c,n,k,b,F,f₀,f₁,S,s₀,s₁,u,t,g,h⟩ := e
  have y : RangeData D m P.a (n+1) z := by rw [← k];exact r
  have l := y.profile.squares
  exact ⟨c,n,k,b,F,f₀,f₁,S,s₀,s₁,u,t,A.cubic_bridge q x c b g l.small,
    A.cubic_bridge q x c b h (by simpa only [Nat.cast_add_one] using l.large)⟩

/-- On the same chosen original marked model, the actual two finite limiting
determinants suffice without FullInterval or a new choice of slow row.
The FastMatch still refers to the surviving local image of that very row. -/
theorem MarkedRows.finite_same_model_ranks
    (q : Nonnegative D) (rd : RangeData D m P.a P.b.toNat z)
    (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (o : Both D P.a (P.b.toNat-1) z)
    (e : A.SingleModel D) (g : A.FastMatch D P z) :
    ∃ N : A.G.rows, EllipticConclusion A.i N D A.C P.a P.b.toNat z ∧
      AtImage A.X D (EPI.Mixed.residual D P) s
        (output A.Y D f (A.S.row (A.G.cls N)) z.num.toNat z.den P.b.toNat P.a.toNat)
        z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z).toNat := by
  obtain ⟨c,n,k,b,F,f₀,f₁,S,s₀,s₁,u,t,g₀,g₁⟩ :=
    A.finite_cubic_match q rd x (A.finite_both_periods rd x e)
  have y : RangeData D m P.a (n+1) z := by rw [← k]; exact rd
  have l := y.profile.squares
  have w₀ := l.small
  have w₁ : Balanced (n+1) (((n+1:ℕ):ℤ)-2*(EPI.Mixed.numbers D).x)
      (EPI.Elliptic.higher P.a (EPI.Mixed.numbers D).x n z) := by
    simpa only [Nat.cast_add_one] using l.large
  have f₀' := A.low_bridge q x c b
    (A.eleven_bridge q x c b (A.plane_bridge x c b (A.period_bridge x c g₀ w₀) w₀) w₀) w₀
  have f₁' := A.low_bridge q x c b
    (A.eleven_bridge q x c b (A.plane_bridge x c b (A.period_bridge x c g₁ w₁) w₁) w₁) w₁
  have hn : 0 < n := by have := (y.powers (by omega)).2; omega
  have o' : Both D P.a n z := by
    simpa only [k,Nat.add_sub_cancel] using o
  have v₀ : Vanishing u n (EPI.Elliptic.lower P.a (EPI.Mixed.numbers D).x n z) :=
    scalar_vanish u w₀ hn (o'.units y.profile hn (u.data n)).1
  have v₁ : Vanishing t (n+1) (EPI.Elliptic.higher P.a (EPI.Mixed.numbers D).x n z) := by
    apply scalar_vanish t w₁ (by omega)
    simpa only [large,UnitTest,Torus.data,Nat.cast_add_one] using
      (o'.units y.profile hn (t.data n)).2
  have h₀ := A.finite_test q (by omega) c b f₀' v₀ w₀
  have h₁ := A.finite_test q (by omega) c b f₁' v₁ w₁
  have hne := A.neq_of_test q (by omega) c w₀ h₀
  obtain ⟨N,r,hImage⟩ := g
  refine ⟨N,?_,hImage⟩
  rw [k]
  exact A.three_lines q hne y c h₀ h₁ N r

end
end EPI.Incidence.Coble.TwoWeights.Applications
