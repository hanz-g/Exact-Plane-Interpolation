import EPIPaperICommonNefJetGermValues

/-! The plane jet at every mark takes its values in the actual local ring modulo the required power. -/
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


abbrev pointJets (m : Ten → ℕ) (v : Ten → K × K) := ∀ j, pointJet (v j) (m j)

def valuesEquiv (m : Ten → ℕ) (v : Ten → K × K) : LocalValues m v ≃ₗ[K] pointJets m v :=
  LinearEquiv.piCongrRight fun j => (pointEquiv (v j) (m j)).toLinearEquiv

def jet (m : Ten → ℕ) (v : Ten → K × K) (d : ℕ) : AmbientTop K d →ₗ[K] pointJets m v :=
  (valuesEquiv m v).toLinearMap.comp (evaluate m v d)

theorem jet_apply (u : AmbientTop K d) (j : Ten) :
    jet m v d u j =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (ringAt (v j)) ^ m j)
        (germMap (v j) (TauCeti.dehomogenize (R := K) (0 : Fin 3)
          ((originalAmbientFormsEquiv K d).symm u).val)) := by
  change pointEquiv (v j) (m j) (evaluate m v d u j) = _
  rw [evaluate_apply,original_ambient_fat_point_class,pointEquiv_mk]


end
end EPI.Incidence.Coble.GeometricNef
