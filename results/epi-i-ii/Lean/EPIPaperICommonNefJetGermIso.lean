import EPIPaperICommonNefJetGerms

/-! Euler characteristic zero gives an isomorphism onto the direct product of the local jets. -/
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


theorem jet_iso (e : planeExact m v (d+1)) (h : euler K (system (ten i) d m) = 0) :
    ∃ b : AmbientTop K d ≃ₗ[K] pointJets m v, b.toLinearMap = jet m v d := by
  obtain ⟨b,t⟩ := square_of_zero i e h
  refine ⟨b.trans (valuesEquiv m v),?_⟩
  rw [jet,← t]
  rfl

def kernel_germ (d : ℕ) (m : Ten → ℕ) :
    Γ(strict v (coords d m),⊤) ≃ₗ[K] LinearMap.ker (jet m v d) :=
  (blowup_kernel i d m).trans (LinearEquiv.ofEq _ _ (by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_ker,jet,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,map_eq_zero_iff _ (valuesEquiv m v).injective]))

include i in
theorem cokernel_germ (d : ℕ) (m : Ten → ℕ) :
    Nonempty (Cohomology (strict v (coords d m)) 1 ≃ₗ[K] linearCokernel (jet m v d)) := by
  obtain ⟨e⟩ := blowup_cokernel i d m
  exact ⟨e.trans (linearCokernelEquivOfSquare _ _ (LinearEquiv.refl K _)
    (valuesEquiv m v) fun _ => rfl)⟩


end
end EPI.Incidence.Coble.GeometricNef
