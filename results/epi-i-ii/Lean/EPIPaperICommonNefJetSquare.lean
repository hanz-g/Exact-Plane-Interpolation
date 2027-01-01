import EPIPaperICommonNefJetPlane

/-! A square exact system yields an explicit linear equivalence with the true evaluation arrow as its underlying map. -/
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

theorem actual_iso (e : planeExact m v (d+1)) (a : tri (d+1) = jetLength m) :
    ∃ b : AmbientTop K d ≃ₗ[K] LocalValues m v, b.toLinearMap = evaluate m v d := by
  obtain ⟨l,h⟩ := actual_atSites_linearEquiv_of_exact_square m v _ a e
  use (sourceEquiv K d).symm.trans (l.trans (localJet m v).symm)
  refine LinearMap.ext fun u => ?_
  obtain ⟨x,rfl⟩ := (sourceEquiv K d).surjective u
  apply (localJet m v).injective
  change localJet m v ((localJet m v).symm (l ((sourceEquiv K d).symm
    (sourceEquiv K d x)))) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,evaluate_commutes]
  exact DFunLike.congr_fun h x

theorem square_of_zero (e : planeExact m v (d+1))
    (h : euler K (system (ten i) d m) = 0) :
    ∃ b : AmbientTop K d ≃ₗ[K] LocalValues m v, b.toLinearMap = evaluate m v d := by
  rw [ten_chi,expected] at h
  exact actual_iso e (by omega)


end
end EPI.Incidence.Coble.GeometricNef
