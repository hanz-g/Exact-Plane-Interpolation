import EPIPaperICommonNefJetOriginalGerm

/-! The direct product is finite. On each factor the map takes the actual germ and reduces modulo the prescribed maximal ideal power. -/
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
attribute [local instance] lineScalars line_tower


abbrev lineJets (m : Ten → ℕ) (v : Ten → K × K) (d : ℕ) := ∀ j, lineJet (v j) d (m j)

def allLines (m : Ten → ℕ) (v : Ten → K × K) (d : ℕ) : pointJets m v ≃ₗ[K] lineJets m v d :=
  LinearEquiv.piCongrRight fun j => toLine (v j) d (m j)

def evaluation (m : Ten → ℕ) (v : Ten → K × K) (d : ℕ) :
    AmbientTop K d →ₗ[K] lineJets m v d :=
  (allLines m v d).toLinearMap.comp (jet m v d)

theorem eval_germ (u : AmbientTop K d) (j : Ten) :
    evaluation m v d u j =
      Submodule.Quotient.mk (p := powerLine (v j) d (m j))
        ((Twist K d).presheaf.germ ⊤ (projectiveMark (v j)) trivial u) := by
  change toLine (v j) d (m j) (jet m v d u j) = _
  rw [jet_apply,toLine_mk,global_germ]


end
end EPI.Incidence.Coble.GeometricNef
