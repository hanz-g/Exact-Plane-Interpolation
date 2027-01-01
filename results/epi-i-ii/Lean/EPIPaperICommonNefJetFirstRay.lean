import EPI.RayFormula
import EPIPaperICommonNefJetAcyclic

/-! All the opening examples on the very same blowup, with actual projective sections and all cohomology degrees. -/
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
open EPI.Orders EPI.Ten

theorem ray_examples (g : EPI.Ten.VeryGeneral v) :
    (∃ b : AmbientTop K 6663 ≃ₗ[K] LocalValues (EPI.TenSmall.orders 2107) v,
      b.toLinearMap = evaluate (EPI.TenSmall.orders 2107) v 6663) ∧
    (∀ q, Subsingleton (Cohomology (strict v (coords 6663 (EPI.TenSmall.orders 2107))) q)) ∧
    (∀ j : Ten, betti K (system (ten g.inj) 6663
      (lowerAt (EPI.TenSmall.orders 2107) j 2106)) 0 = 2107) ∧
    (∀ k : ℕ, 1 ≤ k → betti K (homogeneousLine g.inj (k*6663) (k*2107)) 0 =
      (k-1)*(1079*k-2)/2) ∧
    betti K (homogeneousLine g.inj 13326 4214) 0 = 1078 ∧
    (∀ k : ℕ, 1 ≤ k → betti K (homogeneousLine g.inj (k*19) (k*6)) 0 = (k-1)*(k-2)/2) := by
  obtain ⟨e,a⟩ := homogeneous_zero g.inj (at_first g) (by decide +kernel)
  refine ⟨e,a,fun j => ?_,fun k l => ?_,?_,fun k l => ?_⟩
  · rw [ten_sections]
    exact (g.ray_facts.drop j).1
  · rw [homogeneousLine,ten_sections]
    exact (g.ray l).1
  · rw [homogeneousLine,ten_sections]
    exact g.ray_facts.second.1
  rw [homogeneousLine,ten_sections]
  exact (g.small_ray l).1


end
end EPI.Incidence.Coble.GeometricNef
