import EPIPaperICommonNefUniformCost

/-! Cofinal empty systems detect all effective Cartier divisors, with just a linear Euler deficit and one fixed effective shift. -/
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


theorem no_negative {x M N F : ℝ} (g : ℕ → ℤ)
    (u : ∀ k M₀ : ℕ, ∃ t ≥ M₀, -(M*t + N) - k*(x*t+F) ≤ (g k : ℝ)) :
    0 ≤ x := by
  by_contra! e
  obtain ⟨k,h⟩ := exists_nat_gt (M / (-x))
  rw [div_lt_iff₀ (neg_pos.mpr e)] at h
  have y : 0 < -(M+k*x) := by linarith
  obtain ⟨a,w⟩ := exists_nat_gt (((g k : ℝ)+N+k*F) / (-(M+k*x)))
  obtain ⟨t,b,p⟩ := u k a
  have q := (div_lt_iff₀ y).mp (w.trans_le (Nat.cast_le.mpr b))
  linarith

theorem nef_test (T : LineBundleClass X) (c : I.IsEffectiveCartier) {x M N F : ℝ}
    (u : ∀ M₀ : ℕ, ∃ t ≥ M₀, ∃ A : LineBundleClass X,
      betti K A 0 = 0 ∧ 0 < betti K (A*T) 0 ∧
      -(M*t + N) ≤ (euler K A : ℝ) ∧
      (classIntersectionNumber K X A (divisor c) : ℝ) ≤ x*t+F) : 0 ≤ x := by
  apply no_negative (M:=M) (N:=N) (F:=F) (allowance K T c)
  intro k m
  obtain ⟨t,j,A,e,s,h,q⟩ := u m
  refine ⟨t,j,(sub_le_sub h (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg k))).trans ?_⟩
  exact_mod_cast cost K T e s c k

end
end EPI.Incidence.Coble.GeometricNef
