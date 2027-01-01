import EPIPaperICommonNefJetSquare

/-! Kernel and cokernel identifications retain the same ordered evaluation matrix. -/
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

theorem map_kernel {U V Z W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup Z]
    [AddCommGroup W] [Module K U] [Module K V] [Module K Z] [Module K W]
    (a : U ≃ₗ[K] V) (b : Z ≃ₗ[K] W) (f : U →ₗ[K] Z) (g : V →ₗ[K] W)
    (h : ∀ x, b (f x) = g (a x)) :
    (LinearMap.ker f).map a.toLinearMap = LinearMap.ker g := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [LinearMap.mem_ker,LinearEquiv.coe_toLinearMap,← h,LinearMap.mem_ker.mp hx,map_zero]
  intro t
  obtain ⟨x,rfl⟩ := a.surjective v
  exact ⟨x,LinearMap.mem_ker.mpr (b.injective
    ((h x).trans ((LinearMap.mem_ker.mp t).trans (map_zero b).symm))),rfl⟩

def jetKernel (v : Ten → K × K) (d : ℕ) (m : Ten → ℕ) :
    LinearMap.ker (atSites m v (d+1)) ≃ₗ[K] LinearMap.ker (evaluate m v d) :=
  (sourceEquiv K d).ofSubmodules _ _ (map_kernel _ (localJet m v).symm _ _
    (fun x => (localJet m v).symm_apply_eq.mpr (evaluate_commutes x).symm))

def jetQuotient (v : Ten → K × K) (d : ℕ) (m : Ten → ℕ) :
    linearCokernel (evaluate m v d) ≃ₗ[K] linearCokernel (atSites m v (d+1)) :=
  linearCokernelEquivOfSquare _ _ (sourceEquiv K d).symm (localJet m v) (by
    intro u
    obtain ⟨x,rfl⟩ := (sourceEquiv K d).surjective u
    rw [LinearEquiv.symm_apply_apply]
    exact evaluate_commutes x)


end
end EPI.Incidence.Coble.GeometricNef
