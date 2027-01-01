import EPIPaperICommonNefAllPrimes

/-! The Picard group homomorphism and the marked class of each prime divisor. -/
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



def markedPic : Div →+ Additive (LineBundleClass (general v)) where
  toFun A := Additive.ofMul (signed i A)
  map_zero' := congrArg Additive.ofMul (signed_zero i)
  map_add' A B := congrArg Additive.ofMul (signed_add i A B)

theorem markedPic_injective : Function.Injective (markedPic i) :=
  fun _ _ e => signed_injective i (congrArg Additive.toMul e)

def primeVector [Infinite K] (x : CodimensionOnePoint (general v)) : Div :=
  (prime_class i x).choose

theorem primeVector_effective [Infinite K] (x : CodimensionOnePoint (general v)) :
    Effective v (primeVector i x) ∧ primeVector i x ≠ 0 :=
  ⟨(prime_class i x).choose_spec.1,(prime_class i x).choose_spec.2.1⟩

def vectorSum [Infinite K] (D : SchemeWeilDivisor (general v)) : Div :=
  ∑ x ∈ D.support, D x • primeVector i x

end
end EPI.Incidence.Coble.GeometricNef
