import EPIPaperICommonNefJetVerifiedRange

/-! Maximal rank can be read in either square. No assumption on general position or characteristic is needed. -/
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


def onTargets (m : Ten → ℕ) (v : Ten → K × K) (d : ℕ) :
    Targets K m ≃ₗ[K] lineJets m v d :=
  (localJet m v).symm.trans ((valuesEquiv m v).trans (allLines m v d))

theorem jet_square (x : Lower K (d+1)) :
    onTargets m v d (atSites m v (d+1) x) =
      evaluation m v d (sourceEquiv K d x) := by
  rw [← evaluate_commutes,onTargets,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem max_rank_square {B C D E : Type*} (a : B ≃ D) (b : C ≃ E)
    (f : B → C) (g : D → E) (t : ∀ x, b (f x) = g (a x)) :
    (Function.Injective f ∨ Function.Surjective f) ↔
      Function.Injective g ∨ Function.Surjective g := by
  refine or_congr ⟨fun h x y e => ?_,fun h x y e => a.injective (h ?_)⟩
    ⟨fun h z => ?_,fun h z => ?_⟩
  · obtain ⟨x,rfl⟩ := a.surjective x
    obtain ⟨y,rfl⟩ := a.surjective y
    rw [← t,← t] at e
    exact congrArg a (h (b.injective e))
  · rw [← t,← t,e]
  · obtain ⟨x,rfl⟩ := (b.surjective.comp h) z
    exact ⟨a x,(t x).symm⟩
  obtain ⟨x,e⟩ := (h.comp a.surjective) (b z)
  exact ⟨x,b.injective ((t x).trans e)⟩


end
end EPI.Incidence.Coble.GeometricNef
