import EPIPaperICommonNefSubtractPowers

/-! One fixed effective translation bounds the error term for every empty test. -/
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

variable [X.IsProjectiveOver K] {A B : LineBundleClass X}
  {I : X.IdealSheafData} (d : topologicalKrullDim X ≤ 2)

variable [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))]


abbrev divisor (c : I.IsEffectiveCartier) : LineBundleClass X := (mk c.toInvertibleSheaf)⁻¹

theorem euler_subtract (B : LineBundleClass X) (c : I.IsEffectiveCartier) (k : ℕ) :
    euler K (B * mk c.toInvertibleSheaf^k) =
      euler K B + euler K (mk c.toInvertibleSheaf^k) - euler K (1 : LineBundleClass X) -
      k * classIntersectionNumber K X B (divisor c) := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of K))
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K))
  have d := (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X ↘ Spec (.of K)) (n:=2)).le
  have h := TwoWeights.Lattice.difference K 1 B (mk c.toInvertibleSheaf^k)
  rw [one_mul,one_mul,one_mul,← zpow_natCast,classIntersectionNumber_zpow_right K d,
    zpow_natCast] at h
  rw [divisor,classIntersectionNumber_inv_right K d]
  unfold euler
  linarith

def allowance (T : LineBundleClass X) (c : I.IsEffectiveCartier) (k : ℕ) : ℤ :=
  betti K (mk c.toInvertibleSheaf^k / T) 2 + euler K (1 : LineBundleClass X) -
    euler K (mk c.toInvertibleSheaf^k)

theorem cost (T : LineBundleClass X) (h : betti K A 0 = 0) (s : 0 < betti K (A*T) 0)
    (c : I.IsEffectiveCartier) (k : ℕ) :
    euler K A - k * classIntersectionNumber K X A (divisor c) ≤ allowance K T c k := by
  have d := (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X ↘ Spec (.of K)) (n:=2)).le
  have u := upper_of_empty K (remove K d c h k)
  have q := top_bound K d s (mk c.toInvertibleSheaf^k / T)
  rw [show mk c.toInvertibleSheaf^k / T * (A*T) = A * mk c.toInvertibleSheaf^k by
      rw [mul_comm A T,← mul_assoc,div_mul_cancel,mul_comm]] at q
  rw [euler_subtract] at u
  unfold allowance
  omega

end
end EPI.Incidence.Coble.GeometricNef
