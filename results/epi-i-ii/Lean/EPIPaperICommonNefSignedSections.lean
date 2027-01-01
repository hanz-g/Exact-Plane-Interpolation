import EPIPaperICommonNefRestoreFixed

/-! A signed class is effective exactly when its actual line bundle has a nonzero global section. -/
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


theorem effective_sections (p : Effective v A) : 0 < betti K (signed i A) 0 := by
  apply lt_of_lt_of_le _ (fixed_ends i p.1).1
  rw [positive_class,ten_sections]
  exact effective_positive p

theorem effective_cartier (p : Effective v A) :
    ∃ B : (general v).IdealSheafData, ∃ c : B.IsEffectiveCartier, divisor c = signed i A := by
  have : IsIntegral (general v) := integral (separate i)
  obtain ⟨B,c,e⟩ := represented K (X:=general v) (effective_sections i p)
  exact ⟨B,c,by rw [divisor,e,inv_inv]⟩

theorem effective_iff_sections [Infinite K] (A : Div) :
    Effective v A ↔ 0 < betti K (signed i A) 0 := by
  refine ⟨effective_sections i,fun t => ?_⟩
  have : IsIntegral (general v) := integral (separate i)
  obtain ⟨B,c,e⟩ := represented K (X:=general v) t
  obtain ⟨D,p,l⟩ := divisor_coordinates i c
  rw [divisor,e,inv_inv] at l
  rwa [signed_injective i l]

end
end EPI.Incidence.Coble.GeometricNef
