import EPIPaperICommonNefHorizonSection

/-! A prime over the complement of the distinguished affine chart is the line at infinity. -/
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

open IntegralFiber
open Copies (SpecOf)
variable {f : Bin K} {A : Div}
variable {B : (general v).IdealSheafData} [IsIntegral B.subscheme]


theorem horizon_curve (h : B.IsEffectiveCartier) (z : outside (coordsOf v))
    (l : point B = plain (coordsOf v) z) (a : (outside (coordsOf v)).ι z ∉ Set.range (front K)) :
    B = (horizon K).comap (down (coordsOf v)) ∧ divisor h = signed i Coble.plane := by
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have : IsLocallyNoetherian (general v) :=
    LocallyOfFiniteType.isLocallyNoetherian (general v ↘ Spec (.of K))
  have := horizon_up_integral (show Separated (coordsOf v) from separate i)
  obtain ⟨c,r⟩ := horizon_class i
  have t : (outside (coordsOf v)).ι z ∈ (horizon K).support := by
    by_contra p
    apply a
    change _ ∈ (front K).opensRange
    rw [← horizon_compl]
    exact p
  have e := prime_identity h c (by
    rw [l,support_comap]
    change (plain (coordsOf v) ≫ down (coordsOf v)) z ∈ (horizon K).support
    rw [plain_down]
    exact t)
  exact ⟨e,(congr_divisor h c e).trans r⟩

end
end EPI.Incidence.Coble.GeometricNef
