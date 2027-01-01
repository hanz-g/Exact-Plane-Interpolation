import EPIPaperICommonNefHorizonTransform

/-! The pullback of the coordinate line above the unmarked locus is integral. -/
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

open ProjCoordinates (graded lin inclusion space)
open PlaneOverlap (axis)
open Saturation
open MvPolynomial hiding X
open JacobianOpen
open RadialChart
variable {W : Ten → Fin 2 → K}


theorem horizon_hit (d : Separated W) (y : (horizon K).subscheme) :
    (horizon K).subschemeι y ∈ outside W := by
  have p : (horizon K).subschemeι y ∈ (horizon K).support :=
    (horizon K).range_subschemeι.le (Set.mem_range_self y)
  change _ ∉ ((centre W).support : Set (ProjectiveMarks.Plane K))
  rw [ProjectiveMarks.support d,Set.mem_iUnion]
  rintro ⟨j,x,e⟩
  have h : (horizon K).subschemeι y ∈ (horizon K).support.compl := by
    rw [horizon_compl]
    exact ⟨atMark (W j) x,e⟩
  exact h p

theorem horizon_up_integral (d : Separated W) :
    IsIntegral ((horizon K).comap (down W)).subscheme := by
  have := horizon_integral K
  rw [← horizon_up d]
  apply IntegralFiber.integral_transform this
  obtain ⟨y⟩ : Nonempty (horizon K).subscheme := inferInstance
  have m : y ∈ Set.range (Limits.pullback.snd (outside W).ι (horizon K).subschemeι) := by
    rw [Scheme.Pullback.range_snd,Set.mem_preimage]
    exact ⟨⟨_,horizon_hit d y⟩,rfl⟩
  exact ⟨m.choose⟩

end
end EPI.Incidence.Coble.GeometricNef
