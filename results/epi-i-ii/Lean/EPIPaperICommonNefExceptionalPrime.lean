import EPIPaperICommonNefOutsideExceptional

/-! Any integral effective Cartier curve entirely over the marked centers is one of their projective lines. -/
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


theorem exceptional_curve (h : B.IsEffectiveCartier)
    (e : point B ∉ Set.range (plain (coordsOf v))) :
    ∃ j, B = ExceptionalWeight.point (coordsOf v) j ∧
      divisor h = signed i (Coble.exceptional j) := by
  have : (general v).IsProjectiveOver K := projective (coordsOf v)
  have : IsLocallyNoetherian (general v) :=
    LocallyOfFiniteType.isLocallyNoetherian (general v ↘ Spec (.of K))
  obtain ⟨j,a⟩ := exceptional_locus i e
  have := line_integral i j
  have k := (ExceptionalWeight.one_component (show Separated (coordsOf v) from separate i) j).isEffectiveCartier
  have r := prime_identity h k a
  exact ⟨j,r,(congr_divisor h k r).trans (exceptional_coordinates i j k)⟩

end
end EPI.Incidence.Coble.GeometricNef
