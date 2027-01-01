import EPIPaperICommonNefSignedH0

/-! Top cohomology vanishes for any signed multiplicities in nonnegative plane degree. -/
namespace EPI.Incidence.Coble.GeometricNef
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame EPI.ActualNormalConnecting
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open TauCeti.AlgebraicGeometry (LineBundleClass InvertibleSheaf)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open TauCeti.AlgebraicGeometry.Chow
open scoped AlgebraicGeometry
universe u
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal Cusp
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open ProjectiveMarks BlowCenter CentreCohomology Hartogs BlowBase
open TwoWeights.Lattice
attribute [local instance] Hartogs.over MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K] {v : Ten → K × K} (i : Function.Injective v)

variable {w : Ten → ℝ} {U : Set (Ten → ℝ)}

open Scheme.IdealSheafData TopologicalSpace Order
open EPI.PolynomialJet Bridge
variable {X : Scheme.{u}} {I J : X.IdealSheafData}

open TauCeti.AlgebraicGeometry (SchemeWeilDivisor CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

open EPI.Ten.Nagata
variable {A : Div}

theorem signed_h2 (A : Div) (p : 0 ≤ A.1) : betti K (signed i A) 2 = 0 := by
  have t := (fixed_ends i p).2
  rw [signed_of_nonneg i (positive A),← marked_class] at t
  have : Subsingleton (Cohomology (strict v A⁺) 2) := second_zero i (positive A)
  refine Nat.eq_zero_of_le_zero (t.trans_eq ?_)
  refine (betti_mk K (markedLine (separate i) A⁺) 2).trans ?_
  change Module.finrank K (Cohomology (strict v A⁺) 2) = 0
  exact Module.finrank_zero_of_subsingleton

theorem no_sections [Infinite K] (p : A.1 < 0) : betti K (signed i A) 0 = 0 := by
  by_contra! g
  exact (not_lt.mpr ((effective_iff_sections i A).mpr (Nat.pos_of_ne_zero g)).1) p
end
end EPI.Incidence.Coble.GeometricNef
