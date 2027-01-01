import EPIPaperICommonNefHorizonPrime

/-! Every integral effective Cartier curve has a nonzero effective class in the marked lattice. No genericity assumption. -/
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


theorem curve_coordinates [Infinite K] (h : B.IsEffectiveCartier) :
    ∃ A : Div, Effective v A ∧ A ≠ 0 ∧ divisor h = signed i A := by
  by_cases e : point B ∈ Set.range (plain (coordsOf v))
  · obtain ⟨z,l⟩ := e
    by_cases a : (outside (coordsOf v)).ι z ∈ Set.range (front K)
    · obtain ⟨f,A,p,q,_,b⟩ := affine_curve i h z l.symm a
      refine ⟨A,q.effective,?_,b⟩
      have t : 0 < A.1 := by
        rw [← q.degree]
        exact_mod_cast positive_degree p.ne_zero p.not_isUnit
      intro r
      rw [r] at t
      exact lt_irrefl _ t
    · refine ⟨Coble.plane,Effective.plane v,?_,(horizon_curve i h z l.symm a).2⟩
      exact fun b => one_ne_zero (α:=ℤ) (congrArg Prod.fst b)
  obtain ⟨j,_,r⟩ := exceptional_curve i h e
  refine ⟨Coble.exceptional j,Effective.exceptional v j,?_,r⟩
  intro t
  have z := congrArg (fun A : Div => A.2 j) t
  simp [Coble.exceptional] at z

end
end EPI.Incidence.Coble.GeometricNef
