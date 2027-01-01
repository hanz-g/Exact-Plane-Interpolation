import EPIPaperICommonNefFullPicard

/-! All effective Weil divisors give effective signed classes by adding their prime vectors. -/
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



theorem effective_finite_sum {ι : Type*} (s : Finset ι) (f : ι → Div)
    (h : ∀ j, Effective v (f j)) : Effective v (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Effective.zero _
  | @insert j t a b => rw [Finset.sum_insert a]; exact (h j).add b

theorem effective_vector [Infinite K] (D : SchemeWeilDivisor (general v)) (p : 0 ≤ D) :
    Effective v (vectorSum i D) := by
  apply effective_finite_sum
  intro x
  have a : 0 ≤ D x := p x
  rw [← Int.toNat_of_nonneg a,natCast_zsmul]
  exact (primeVector_effective i x).1.multiple _

theorem vector_eq_signed [Infinite K] (D : SchemeWeilDivisor (general v)) :
    signed i (vectorSum i D) = (weilClass i D).toMul :=
  congrArg Additive.toMul (vectorSum_class i D)

end
end EPI.Incidence.Coble.GeometricNef
