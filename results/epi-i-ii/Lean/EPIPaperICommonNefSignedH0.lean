import EPIPaperICommonNefNegativeMeasure

/-! Actual h⁰ of the signed line bundle equals the truncated plane-system dimension. -/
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


theorem remove_exceptional (A : Div) (p : 0 ≤ A.1) :
    betti K (signed i A) 0 = betti K (signed i A⁺) 0 := by
  by_cases a : ∀ j, 0 ≤ A.2 j
  · rw [posPart_eq_self.mpr (show 0 ≤ A from ⟨p,a⟩)]
  push Not at a
  obtain ⟨j,t⟩ := a
  rw [← negative_step i j t,remove_exceptional (A - Coble.exceptional j)
    (by simpa only [Prod.fst_sub,exceptional_degree,sub_zero] using p),same_positive j t]
termination_by excess A
decreasing_by exact decrease j t

theorem signed_sections (A : Div) (p : 0 ≤ A.1) :
    betti K (signed i A) 0 = planeDim (ordersOf A) v (A.1.toNat+1) := by
  rw [remove_exceptional i A p,positive_class,ten_sections]

end
end EPI.Incidence.Coble.GeometricNef
