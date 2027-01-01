import EPIPaperICommonNefMarkedSystems

/-! Pair a test system with any geometric class without representing that class in marked coordinates. -/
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


theorem coordinate_sum (f : (ℕ × (ι → ℕ)) →+ ℤ) (t : ℕ) (m : ι → ℕ) :
    f (t,m) = t*f (1,0) + ∑ i, m i * f (0, Pi.single i 1) := by
  have h : (t,m) =
      t • ((1,0) : ℕ × (ι → ℕ)) + ∑ i, m i • ((0, Pi.single i 1) : ℕ × (ι → ℕ)) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [h,map_add,map_nsmul,map_sum]
  simp only [map_nsmul]
  simp only [nsmul_eq_mul]

def intersection_map (R : LineBundleClass X) : (ℕ × (ι → ℕ)) →+ ℤ where
  toFun z := classIntersectionNumber K X (P z).toMul R
  map_zero' := by rw [map_zero]; exact classIntersectionNumber_one_left R
  map_add' := by
    intro a b
    have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
    have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K))
    have d := (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ↘ Spec (.of K)) (n:=2)).le
    rw [map_add]
    exact classIntersectionNumber_mul_left K d _ _ R

theorem geometric_sum (R : LineBundleClass X) (t : ℕ) (m : ι → ℕ) :
    classIntersectionNumber K X (system P t m) R =
      t*classIntersectionNumber K X (system P 1 0) R +
        ∑ i, m i*classIntersectionNumber K X (system P 0 (Pi.single i 1)) R :=
  coordinate_sum (intersection_map K P R) t m

end
end EPI.Incidence.Coble.GeometricNef
