import BiranIIOriginalNativeAllMovingMemberBound
import BiranIINativeFixedFreeLineWeilRepresentation

/-! The actual fixed-free invertible line on the SAME original two-stage
marked surface is represented by an actual moving Weil divisor; the
strict native all-moving estimate transmits its native class and H0.
This common interface serves both unconditional Lemma 11.3 and the
κ-special branch of Theorem 11.1. -/
namespace BiranII.OriginalNativeFixedFreeLineBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open TauCeti.AlgebraicGeometry SchemeWeilDivisor Scheme.CartierDivisor
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass TauCeti.AlgebraicGeometry.Chow
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenBase
open EPIPaperI.OriginalX0MarkedPointNativeReadback
open BiranII.OriginalMovingScalarTower BiranII.OriginalAffineFactorOpen
open BiranII.OriginalAffineFactorOpenOrders BiranII.OriginalFiniteMovingPrimitiveBoundary
open BiranII.OriginalFiniteSecondMarkedProjectiveFactorial
open BiranII.OriginalFiniteTwoStageRationalFunctionField
open EPI.NativeMovingCartierPrimeAvoidance EPI.NativeCartierRationalSectionBasis
open BiranII.OriginalMovingRigidCoordinateCore BiranII.OriginalMovingRigidScalarCoordinateStep
open BiranII.OriginalMovingPrimitiveBasisCore BiranII.OriginalMovingNormalizedOrbitCore
open BiranII.NativeMovingRigidSignedOrbitCore
open BiranII.NativeFixedFreeLineWeilRepresentation
open BiranII.OriginalNativeAllMovingMemberBound
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v w
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalX₀CoverParameterization_openImmersion

theorem actual_original_native_fixed_free_line_bound
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {ι : Type v} [Fintype ι] {ρ : Type w} [Fintype ρ] (S : OriginalSurface k ι ρ) :
    let _ : S.X.Over (Spec (CommRingCat.of k)) := ⟨S.ground⟩
    let geom := actual_original_finite_second_marked_projective_factorial S.p S.hp S.q S.hq S.hDistinct
    let _ : IsIntegral S.X := geom.1
    let _ : IsProper S.ground := geom.2.1
    let _ : IsNoetherian S.X := isNoetherian_of_finiteType S.ground
    let _ : S.X.IsProjectiveOver k := geom.2.2.2.1
    let _ : ∀ x : S.X, UniqueFactorizationMonoid (S.X.presheaf.stalk x) := geom.2.2.2.2.1
    let hdim : topologicalKrullDim S.X ≤ 2 := geom.2.2.2.2.2.le
    ∀ M : InvertibleSheaf S.X,
      (∀ η : CodimensionOnePoint S.X, ∃ z : Γ(M.obj,⊤),
        (η : S.X) ∈ M.obj.nonvanishingLocus z) →
      0 ≤ classIntersectionNumber k S.X (mk M) (mk M) →
      eulerCharLinearForm k hdim (Additive.ofMul (mk M)) < 0 →
      (Module.finrank k Γ(M.obj,⊤) : ℝ) ≤ 1 + max
        (Real.sqrt (classIntersectionNumber k S.X (mk M) (mk M) : ℝ) +
          (classIntersectionNumber k S.X (mk M) (mk M) : ℝ)/2)
        (-(eulerCharLinearForm k hdim (Additive.ofMul (mk M)) : ℝ)/2) := by
  classical
  intro ov geom intX properX noethX projX factX hdim M hNoFixed hSquare hLinear
  let _ : S.X.Over (Spec (CommRingCat.of k)) := ov
  let _ : IsIntegral S.X := intX
  let _ : IsProper S.ground := properX
  let _ : IsNoetherian S.X := noethX
  let _ : S.X.IsProjectiveOver k := projX
  let _ : ∀ x : S.X, UniqueFactorizationMonoid (S.X.presheaf.stalk x) := factX
  by_cases hPositive : 0 < Module.finrank k Γ(M.obj,⊤)
  · obtain ⟨D,_hD,_hDClass,hMove,hLine,hRank⟩ :=
      actual_native_fixed_free_line_weil_representation k M hPositive hNoFixed
    let B := actualMovingLine D
    have hSq : 0 ≤ classIntersectionNumber k S.X (mk B) (mk B) := by
      change 0 ≤ classIntersectionNumber k S.X (mk (actualMovingLine D)) (mk (actualMovingLine D))
      rw [hLine]
      exact hSquare
    have hLin : eulerCharLinearForm k hdim (Additive.ofMul (mk B)) < 0 := by
      change eulerCharLinearForm k hdim (Additive.ofMul (mk (actualMovingLine D))) < 0
      rw [hLine]
      exact hLinear
    have hBound := actual_original_native_all_moving_member_bound S D hMove hSq hLin
    change (Module.finrank k Γ((actualMovingLine D).obj,⊤) : ℝ) ≤ 1 + max
      (Real.sqrt (classIntersectionNumber k S.X (mk (actualMovingLine D)) (mk (actualMovingLine D)) : ℝ) +
        (classIntersectionNumber k S.X (mk (actualMovingLine D)) (mk (actualMovingLine D)) : ℝ)/2)
      (-(eulerCharLinearForm k hdim (Additive.ofMul (mk (actualMovingLine D))) : ℝ)/2) at hBound
    rw [hRank,hLine] at hBound
    exact hBound
  · have hZero : Module.finrank k Γ(M.obj,⊤) = 0 := Nat.eq_zero_of_not_pos hPositive
    rw [hZero,Nat.cast_zero]
    have hK : (0 : ℝ) ≤ -(eulerCharLinearForm k hdim (Additive.ofMul (mk M)) : ℝ)/2 := by
      have h : (eulerCharLinearForm k hdim (Additive.ofMul (mk M)) : ℝ) ≤ 0 := by
        exact_mod_cast hLinear.le
      linarith
    exact add_nonneg (by norm_num) (hK.trans (le_max_right _ _))

end
end BiranII.OriginalNativeFixedFreeLineBound
