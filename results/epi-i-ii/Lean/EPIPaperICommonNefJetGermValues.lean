import EPIPaperICommonNefJetMarkedStalk

/-! Passing from the affine chart to the actual stalk leaves every finite jet unchanged, including the zero-order case. -/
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
open EPIPaperI.CriticalOriginalProperAmbientH0FatPointJets
open EPIPaperI.CriticalProjectiveFormsFatPointJets
open BiranII.OriginalSelectedPlaneHomogeneousSections
open EPI.CobleOriginalPlaneExactSquareEvaluation
open EPI.TenSmall EPI.Sextic
variable {d n : ℕ} {m : Ten → ℕ}
attribute [local instance] planeOver
open EPILinearEquivCokernelOfSquare
open EPI.Roster.Direct
open EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open BiranII.SelectedOriginalPlaneJetSite
variable (p : K × K)
attribute [local instance] mark_maximal chartAlgebra stalk_localizes

abbrev groundAt : Algebra K (ringAt p) :=
  ((germMap p).comp (algebraMap K (EPIOneMarkedRees.R K))).toAlgebra

attribute [local instance] groundAt

theorem ground_tower : IsScalarTower K (EPIOneMarkedRees.R K) (ringAt p) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] ground_tower

abbrev pointJet (n : ℕ) := ringAt p ⧸ IsLocalRing.maximalIdeal (ringAt p) ^ n

def pointEquiv (n : ℕ) : (EPIOneMarkedRees.R K ⧸ (markedIdeal p)^n) ≃ₐ[K] pointJet p n :=
  (IsLocalization.AtPrime.equivQuotMaximalIdealPow (markedIdeal p) (ringAt p) n).restrictScalars K

theorem pointEquiv_mk (n : ℕ) (f : EPIOneMarkedRees.R K) :
    pointEquiv p n (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringAt p)^n) (germMap p f) :=
  IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk (markedIdeal p) (ringAt p) n f


end
end EPI.Incidence.Coble.GeometricNef
