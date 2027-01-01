import EPIPaperICommonNefCoordinates

/-! A signed error bound for rounding, including all exceptional directions. -/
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


theorem rounding_error (u : ∀ i, 0 ≤ w i) (t : ℕ) (b : ι → ℤ) (a : ℤ) :
    ((t:ℝ)*a + ∑ i, (outward w t i:ℝ)*b i) ≤
      ((a:ℝ) + ∑ i, w i*b i)*t + ∑ i, 2*|(b i:ℝ)| := by
  rw [add_mul,Finset.sum_mul,add_assoc,← Finset.sum_add_distrib,mul_comm (t:ℝ)]
  apply add_le_add_right
  refine Finset.sum_le_sum (fun i _ => ?_)
  obtain ⟨l,r⟩ := outward_lt u t i
  have d : 0 ≤ (outward w t i:ℝ)-t*w i := by linarith
  have e := mul_le_mul_of_nonneg_left (le_abs_self (b i:ℝ)) d
  have f := mul_le_mul_of_nonneg_right (show (outward w t i:ℝ)-t*w i ≤ 2 by linarith)
    (abs_nonneg (b i:ℝ))
  linarith

def errorBound (R : LineBundleClass X) :=
  ∑ i, 2*|(classIntersectionNumber K X (system P 0 (Pi.single i 1)) R : ℝ)|

theorem rounded (u : ∀ i, 0 ≤ w i) (t : ℕ) (R : LineBundleClass X) :
    (classIntersectionNumber K X (system P t (outward w t)) R : ℝ) ≤
      along K P R w * t + errorBound K P R := by
  rw [geometric_sum K]
  push_cast
  exact rounding_error u t _ _

end
end EPI.Incidence.Coble.GeometricNef
