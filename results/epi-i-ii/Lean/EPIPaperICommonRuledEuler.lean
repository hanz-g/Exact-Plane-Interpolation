import EPIPaperICommonLineEuler

/-! Riemann–Roch for any extension of a line by the trivial bundle on a smooth projective curve. The extension class does not occur. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace


open EPI.Incidence.Coble.CurveEuler
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {a b : ℤ}
open Finset
variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj}
    {z : j ≫ π = 0} [V.IsQuasicoherent] {x : ℤ}
open TauCeti.AlgebraicGeometry (LineBundleClass)
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [ConnectedSpace X]

theorem twice_weight (n : ℕ) (d b a : ℤ) :
    2 * (∑ i ∈ range (n+1), (i*d+b+a)) = (n+1:ℤ)*(n*d+2*(b+a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

theorem euler_rank (a₀ : (ShortComplex.mk j π z).ShortExact)
    (e : eulerCharBelow K X (𝟙_ X.Modules) 2 = a)
    (L : InvertibleSheaf X) (n : ℕ) :
    (n+1:ℤ)*(n*M.eulerDegree K + 2*(L.eulerDegree K + a)) ≤
      2*(Module.finrank K Γ(symPow V n ⊗ L.obj,⊤):ℤ) := by
  rw [← twice_weight]
  exact mul_le_mul_of_nonneg_left
    (euler_le (graded_value a₀ L _ (powers_value e M L) n)) (by decide)

variable (K) in
theorem degree_dual (M : InvertibleSheaf X) :
    M.dual.eulerDegree K = - M.eulerDegree K := by
  have h := congrArg (LineBundleClass.eulerDegree K) (mul_inv_cancel (LineBundleClass.mk M))
  rw [LineBundleClass.eulerDegree_mul_of_smooth,LineBundleClass.inv_mk,
    LineBundleClass.eulerDegree_mk,LineBundleClass.eulerDegree_mk,LineBundleClass.eulerDegree_one] at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
