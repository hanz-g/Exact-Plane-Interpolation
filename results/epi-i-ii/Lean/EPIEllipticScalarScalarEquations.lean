import EPIEllipticScalarExactImage

/-! The single shift is the binomial matrix in all characteristics. The same equations apply to sections in the image and to arbitrary test tuples. -/
namespace EPI.Elliptic.Scalar
open Polynomial
set_option autoImplicit false
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {s : PowerSeries K}
local notation "P₀" => PowerSeries K


def combination (c : P₀) (x : Coords K n) (k : ℕ) :=
  ∑ i, ((i.val.choose k : ℕ) : P₀) * x i * (-c)^(i.val-k)

theorem combination_eq (c : P₀) (x : Coords K n) (k : ℕ) :
    (taylor (-c) (binary x)).coeff k = combination c x k := by
  rw [taylor_coeff,binary,map_sum,eval_finsetSum,combination]
  apply Finset.sum_congr rfl
  intro i _
  rw [C_mul_X_pow_eq_monomial,hasseDeriv_monomial,eval_monomial]

theorem conditions (c : P₀) (u : Fin (n+1) → ℕ) (x : Coords K n) :
    (∀ i, PowerSeries.X^(n-i.val+u i) ∣ combination c x i.val) ↔
      ∃! y : Coords K n, flag PowerSeries.X u y ∧ project PowerSeries.X c y = binary x := by
  rw [← image_iff PowerSeries.X_ne_zero _ _ (degree_binary x)]
  simp only [scalarJets,combination_eq]

end
end EPI.Elliptic.Scalar
