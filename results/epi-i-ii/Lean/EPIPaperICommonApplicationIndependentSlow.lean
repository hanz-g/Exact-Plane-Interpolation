import EPIPaperICommonApplicationFiniteMarkedComparison

/-! Separate the two finite slow comparisons from the choice of the fast row. The elliptic input only depends on the residual class and its power, and works for all nonzero slow extension classes. -/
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


def MarkedRows.SlowMatch (D : Div) (b : ℕ) : Prop :=
  ∃ (c : A.ThreeLines D) (n : ℕ), b = n+1 ∧ c.Simple ∧
    ∃ (F : Type u) (_ : Field F) (_ : CharZero F) (S : Type u) (_ : Field S)
      (_ : Algebra (LaurentSeries F) S) (u t : Torus F D),
      A.FiniteReads c S u n ∧ A.FiniteReads c S t (n+1)

def MarkedRows.FastMatch (D : Div) (P : Powers) (z : ℚ) : Prop :=
  ∃ N : A.G.rows, A.G.cls N ≠ 0 ∧
    AtImage A.X D (EPI.Mixed.residual D P) s
      (output A.Y D f (A.S.row (A.G.cls N)) z.num.toNat z.den P.b.toNat P.a.toNat)
      z.den z.num.toNat P.a.toNat P.b.toNat (fastNeed D P z).toNat

theorem MarkedRows.match_scalars (q : Prepared v D m P z) (j : FullInterval D m)
    (d : LineBundleClass.mk (conormalBundle A.G.cartier) ≠ LineBundleClass.mk A.traceLine)
    (h : A.SlowMatch D P.b.toNat) (g : A.FastMatch D P z) : A.scalarData D P z := by
  obtain ⟨c,n,e,b,F,f₀,f₁,S,s₀,s₁,u,t,y₀,y₁⟩ := h
  obtain ⟨N,r,G⟩ := g
  obtain ⟨Z,_,i⟩ := A.lift_lines d N r c
  have y : RangeData D m P.a (n+1) z := by rw [← e];exact q.range
  obtain ⟨k₀,k₁⟩ := both_scalar y j u t
  have l := y.profile.squares
  exact ⟨N,Z,n,e,i _ _ (A.finite_test q.basic j.1 c b y₀ k₀ l.small),
    i _ _ (A.finite_test q.basic j.1 c b y₁ k₁ (by simpa only [Nat.cast_add_one] using l.large)),G⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
