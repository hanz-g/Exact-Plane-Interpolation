import EPIPaperICommonNefJetTransform

/-! The evaluation of actual projective-plane sections has kernel H⁰ and cokernel H¹ on the given blowup. -/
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

theorem same_system (d : ℕ) (m : Ten → ℕ) :
    Coble.sections v (coords d m) = EPI.PolynomialJet.system m v d := by
  rw [Coble.sections,orders]
  simp only [coords,Int.toNat_natCast]

def blowup_kernel (d : ℕ) (m : Ten → ℕ) :
    Γ(strict v (coords d m),⊤) ≃ₗ[K] LinearMap.ker (evaluate m v d) :=
  (planeEquiv i _).trans ((LinearEquiv.ofEq _ _ (same_system d m)).trans
    ((systemEquiv m v d).symm.trans (jetKernel v d m)))

include i in
theorem blowup_cokernel (d : ℕ) (m : Ten → ℕ) :
    Nonempty (Cohomology (strict v (coords d m)) 1 ≃ₗ[K] linearCokernel (evaluate m v d)) := by
  obtain ⟨e⟩ := surface_coker i (coords d m)
  have j := e.trans (actualNormalPackedJetCokernelEquiv K v (coords d m)).symm
  rw [orders,show (coords d m).1.toNat = d from Int.toNat_natCast _] at j
  exact ⟨j.trans (jetQuotient v d m).symm⟩


end
end EPI.Incidence.Coble.GeometricNef
