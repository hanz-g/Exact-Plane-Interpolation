import EPIPaperICommonNefEffectiveDecomposition

/-! Restoring all negative exceptional entries can only increase h⁰ and preserves vanishing in degree two. -/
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


theorem positive_class (A : Div) :
    signed i A⁺ = system (ten i) A.1.toNat (ordersOf A) := by
  rw [ten_system]
  apply congrArg (signed i)
  refine Prod.ext ?_ (funext fun j => ?_)
  · change max A.1 0 = (A.1.toNat:ℤ)
    omega
  change max (A.2 j) 0 = ((A.2 j).toNat:ℤ)
  omega

theorem fixed_ideal (p : 0 ≤ A.1) :
    ∃ B : (general v).IdealSheafData, ∃ c : B.IsEffectiveCartier,
      signed i A * mk c.toInvertibleSheaf = signed i A⁺ := by
  have q : (A⁻).1.toNat = 0 := by
    change (max (-A.1) 0).toNat = 0
    omega
  have c := ExceptionalWeight.cartier (show Separated (coordsOf v) from separate i) (ordersOf A⁻)
  refine ⟨_,c,?_⟩
  have t : SectionCurve.strictClass i A⁻ = mk c.toInvertibleSheaf := by
    rw [SectionCurve.strictClass,q,total_zero,one_mul]
  rw [signed_of_nonneg i (positive A),signed,t,div_mul_cancel]

theorem fixed_ends (p : 0 ≤ A.1) :
    betti K (signed i A⁺) 0 ≤ betti K (signed i A) 0 ∧
      betti K (signed i A) 2 ≤ betti K (signed i A⁺) 2 := by
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  obtain ⟨B,c,t⟩ := fixed_ideal i p
  rw [← t]
  exact subtract K (X:=general v) (dimension (separate i)).le c _

end
end EPI.Incidence.Coble.GeometricNef
