import EPICobleOriginalPlaneExactBinomialSquareEvaluation
import BiranIIOriginalSelectedPlaneHomogeneousSections
import EPIPaperIFiniteStripReduction
import EPIPaperICommonApplicationGeometricModel

/-! Actual global sections of the projective twisting sheaf and the linear map to the marked Artin quotients. -/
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

abbrev planeOver (K : Type u) [Field K] : (Proj (planeGrading K)).Over (Spec (.of K)) :=
  ⟨Proj.toSpecCoeff (R:=K) (planeGrading K)⟩

attribute [local instance] planeOver

def sourceEquiv (K : Type u) [Field K] (d : ℕ) : Lower K (d+1) ≃ₗ[K] AmbientTop K d :=
  (formsOfJetCoefficients d).trans (actualOriginalFin3HomogeneousGroundSections K d)

def evaluate (m : Ten → ℕ) (v : Ten → K × K) (d : ℕ) : AmbientTop K d →ₗ[K] LocalValues m v :=
  (originalFatPointValues m v d).comp
    (actualOriginalFin3HomogeneousGroundSections K d).symm.toLinearMap

theorem evaluate_apply (u : AmbientTop K d) :
    evaluate m v d u = originalAmbientFatPointValues m v d u := rfl

theorem evaluate_commutes (x : Lower K (d+1)) :
    localJet m v (evaluate m v d (sourceEquiv K d x)) = atSites m v (d+1) x :=
  original_ambient_global_jet_square m v d x


end
end EPI.Incidence.Coble.GeometricNef
