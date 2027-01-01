import EPIPaperICommonApplicationEllipticPaperHypotheses

/-! I, Proposition 5.1. Both integers in the loss identity are doubled before taking the difference. -/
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




def MarkedRows.ellipticStatement : Prop :=
  (∃ N : A.G.rows, A.nonsplit N) ∧
  ∃ ε > (0:ℝ), ∃ M > (0:ℝ), ∀ (D : Div) (m : ℝ), M ≤ m →
    |(D.1:ℝ)/m - Real.sqrt 10| < ε →
    (∀ j, |(D.2 j:ℝ)/m-1| < ε) →
    ∀ (a : ℤ) (b : ℕ) (z : ℝ) (eₛ : ℤ),
      (b:ℝ) ≤ 0.095*m → 0 < z → z ≤ 1/2 → 1 < (a:ℝ)-z*b →
      2 * (-eₛ) = (b:ℤ)*((b:ℤ)-1-2*(EPI.Mixed.numbers D).x) -
        2 * ∑ j ∈ Finset.range b, (a - ⌊z*((b:ℝ)-j)⌋) →
      0 ≤ eₛ → eₛ ≤ (b:ℤ)-a-(EPI.Mixed.numbers D).x →
      ∀ N : A.G.rows, A.nonsplit N →
        (∀ j : ℕ, j ≤ b → (slowWeights a b z j : ℤ) = a - ⌊z*((b:ℝ)-j)⌋) ∧
        slowSections A.i N D A.C a b z (b-1) = ⊥ ∧
        (finrank K (slowSections A.i N D A.C a b z b):ℤ) =
          (b:ℤ)-a-(EPI.Mixed.numbers D).x-eₛ ∧
        Function.Injective (slowTop A.i N D A.C a b z) ∧
        (0 < (b:ℤ)-a-(EPI.Mixed.numbers D).x →
          (topCodim A.i N D A.C a b z : ℤ) = eₛ)

theorem MarkedRows.to_elliptic_statement
    (r : ∃ N : A.G.rows, A.G.cls N ≠ 0) (h : A.PropositionFiveOne) :
    A.ellipticStatement := by
  obtain ⟨N,u⟩ := r
  obtain ⟨ε,e,M,w,F⟩ := h
  refine ⟨⟨N,(A.nonsplit_iff _).mpr u⟩,ε,e,M,w,?_⟩
  intro D m t d l a b z eₛ c p s g q lo hi R n
  have eq := (elliptic_loss_iff _).mp q
  subst eₛ
  have y := F D m t ⟨d,l⟩ a b z ⟨c,p,s,g,lo,hi⟩ R ((A.nonsplit_iff _).mp n)
  exact ⟨elliptic_weights p g,y.predecessor,y.dimension,y.injective,y.codimension⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
