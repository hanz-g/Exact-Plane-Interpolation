import EPIPaperICommonApplicationBalancedOnOneCubic
import EPIPaperICommonApplicationSingleTest

/-! Both ranks, injectivity and exact quotient codimension for any nonsplit extension and any admissible real speed -/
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



theorem MarkedRows.elliptic_rank (q : Nonnegative D) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (j : FullInterval D m) (h : A.SingleModel D)
    (N : A.G.rows) (r : A.G.cls N ≠ 0)
    {k : ℕ} (y : RangeData D m a k w) :
    EllipticConclusion A.i N D A.C a k w := by
  have pos := (y.powers j.1).2
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
  obtain ⟨c,n,e,b,F,f₀,f₁,S,s₀,s₁,u,t,y₀,y₁⟩ := A.real_slow_match q x h y
  have : l = n := Nat.succ.inj e
  subst n
  obtain ⟨k₀,k₁⟩ := both_scalar y j u t
  have s := y.profile.squares
  have lower := A.finite_test q j.1 c b y₀ k₀ s.small
  have upper := A.finite_test q j.1 c b y₁ k₁ (by simpa only [Nat.cast_add_one] using s.large)
  obtain ⟨Z,_,i⟩ := A.lift_lines (A.neq_of_test q j.1 c s.small lower) N r c
  exact Z.scalar_ranks q y (i _ _ lower) (i _ _ upper)

end
end EPI.Incidence.Coble.TwoWeights.Applications
