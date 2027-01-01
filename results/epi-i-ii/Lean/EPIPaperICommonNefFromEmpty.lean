import EPIPaperICommonNefBoundedError

/-! Unbounded empty outward roundings imply nefness against all geometric Cartier curves. -/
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
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

open scoped Classical
variable [X.IsProjectiveOver K] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]
    (P : Marks ι X) {I : X.IdealSheafData}


variable {K P}

omit [X.IsProjectiveOver K] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))] in
theorem Standard.raise (h : Standard K P)
    (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1) (t : ℕ) :
    0 < betti K (system P t (outward w t) * system P (3*Fintype.card ι) 0) 0 := by
  rw [← add_system,add_zero]
  have z := (positive_shift u s t).trans_le (h _ _).2
  omega

theorem Standard.positive (h : Standard K P)
    (u : ∀ i, 0 ≤ w i) (s : ∑ i, w i ^ 2 = 1)
    (a : EmptyTests K P w) : Nef K P w := by
  intro I c
  apply nef_test K (system P (3*Fintype.card ι) 0) c
    (M:=(5*(∑ i, w i)-3)/2) (N:=3*(Fintype.card ι:ℝ)) (F:=errorBound K P (divisor c))
  intro M₀
  obtain ⟨t,r,e⟩ := a M₀
  refine ⟨t,r,system P t (outward w t),e,h.raise u s t,?_,rounded K P u t _⟩
  rw [(h _ _).1]
  linarith [expected_low u s t]

end
end EPI.Incidence.Coble.GeometricNef
