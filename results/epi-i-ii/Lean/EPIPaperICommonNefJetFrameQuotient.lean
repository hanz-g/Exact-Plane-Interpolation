import EPIPaperICommonNefJetTwistGerm

/-! A framed line has scalar jets modulo every ideal, functorially on representatives. -/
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


def modFrame {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (b : R ≃ₗ[R] N) (J : Ideal R) :
    (R ⧸ J) ≃ₗ[R] N ⧸ J • (⊤ : Submodule R N) :=
  Submodule.Quotient.equiv J _ b (by
    have h : J • (⊤ : Ideal R) = J := by rw [Ideal.smul_eq_mul,Ideal.mul_top]
    conv_lhs => rw [← h]
    rw [Submodule.map_smul'',Submodule.map_top,LinearEquiv.range])

theorem modFrame_mk {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (b : R ≃ₗ[R] N) (J : Ideal R) (r : R) :
    modFrame b J (Ideal.Quotient.mk J r) =
      Submodule.Quotient.mk (p := J • (⊤ : Submodule R N)) (b r) := rfl


end
end EPI.Incidence.Coble.GeometricNef
