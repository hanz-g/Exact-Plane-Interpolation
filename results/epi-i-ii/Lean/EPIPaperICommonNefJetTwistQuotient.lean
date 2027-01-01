import EPIPaperICommonNefJetFrameQuotient

/-! Actual 𝒪(d) stalk jets, including order zero, in the chosen standard chart. -/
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
attribute [local instance] groundAt ground_tower
open EPIPaperI.CriticalProperRelativeTwistFrame


abbrev powerLine (d n : ℕ) : Submodule (ringAt p) (twistAt p d) :=
  IsLocalRing.maximalIdeal (ringAt p) ^ n • (⊤ : Submodule (ringAt p) (twistAt p d))

abbrev lineJet (d n : ℕ) : Type u := twistAt p d ⧸ powerLine p d n

abbrev lineScalars (d n : ℕ) : Module K (lineJet p d n) :=
  Module.compHom _ (algebraMap K (ringAt p))

attribute [local instance] lineScalars

theorem line_tower (d n : ℕ) : IsScalarTower K (ringAt p) (lineJet p d n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] line_tower

def toLine (d n : ℕ) : pointJet p n ≃ₗ[K] lineJet p d n :=
  (modFrame (freeFrame p d) (IsLocalRing.maximalIdeal (ringAt p) ^ n)).restrictScalars K

theorem toLine_mk (d n : ℕ) (z : ringAt p) :
    toLine p d n (Ideal.Quotient.mk _ z) =
      Submodule.Quotient.mk (p := powerLine p d n) (freeFrame p d z) := rfl


end
end EPI.Incidence.Coble.GeometricNef
