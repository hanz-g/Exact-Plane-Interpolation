import EPIPaperICommonNefJetAllDegrees

/-! Acyclicity of the strict system at every exact square, and the displayed projective evaluation isomorphism. -/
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

theorem acyclic (e : planeExact m v (d+1)) (x : euler K (system (ten i) d m) = 0) (q : ℕ) :
    Subsingleton (Cohomology (strict v (coords d m)) q) := by
  by_cases h : 2 ≤ q
  · exact higher_zero i d m q h
  apply vanish_of_number i
  interval_cases q
  · rw [(plane_exact_iff i d m).mp e,x]
    rfl
  rw [(first_iff i d m).mp e,x,neg_zero]
  rfl

theorem homogeneous_zero (h : HomogeneousAt i d n) (x : χ d n = 0) :
    (∃ b : AmbientTop K d ≃ₗ[K] LocalValues (EPI.TenSmall.orders n) v,
      b.toLinearMap = evaluate (EPI.TenSmall.orders n) v d) ∧
    ∀ q, Subsingleton (Cohomology (strict v (coords d (EPI.TenSmall.orders n))) q) := by
  have k := (equal_chi i d n).trans x
  exact ⟨h.2 k,acyclic i ((homogeneous_iff i d n).mp h) k⟩


end
end EPI.Incidence.Coble.GeometricNef
