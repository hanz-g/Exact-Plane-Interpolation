import EPIPaperICommonNefJetEvaluation

/-! Dimension, kernel and cokernel for the ordinary jet evaluation with its original target. -/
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


def lineCoordinates (d n : ℕ) : lineJet p d n ≃ₗ[K] Lower K n :=
  (toLine p d n).symm.trans ((pointEquiv p n).toLinearEquiv.symm.trans (quotientJet p n))

theorem jet_length (d n : ℕ) : Module.finrank K (lineJet p d n) = (n+1).choose 2 := by
  rw [(lineCoordinates p d n).finrank_eq,lower_dimension,original_plane_tri_eq_binomial]

def eval_kernel (d : ℕ) (m : Ten → ℕ) :
    Γ(strict v (coords d m),⊤) ≃ₗ[K] LinearMap.ker (evaluation m v d) :=
  (kernel_germ i d m).trans (LinearEquiv.ofEq _ _ (by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_ker,evaluation,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,map_eq_zero_iff _ (allLines m v d).injective]))

include i in
theorem eval_cokernel (d : ℕ) (m : Ten → ℕ) :
    Nonempty (Cohomology (strict v (coords d m)) 1 ≃ₗ[K] linearCokernel (evaluation m v d)) := by
  obtain ⟨e⟩ := cokernel_germ i d m
  exact ⟨e.trans (linearCokernelEquivOfSquare _ _ (LinearEquiv.refl K _)
    (allLines m v d) fun _ => rfl)⟩

theorem eval_iso (e : planeExact m v (d+1)) (h : euler K (system (ten i) d m) = 0) :
    ∃ b : AmbientTop K d ≃ₗ[K] lineJets m v d, b.toLinearMap = evaluation m v d := by
  obtain ⟨b,t⟩ := jet_iso i e h
  refine ⟨b.trans (allLines m v d),?_⟩
  rw [evaluation,← t]
  rfl


end
end EPI.Incidence.Coble.GeometricNef
