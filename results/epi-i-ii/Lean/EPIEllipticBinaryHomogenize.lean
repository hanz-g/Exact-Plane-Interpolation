import EPIEllipticBinaryPolynomial

/-! Homogenization restores the two fibre functions with no division in the truncated base ring. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {r u v : PowerSeries S}
variable {ξ : PowerSeries K}
variable {x y : Rows S n}


variable [CharZero K]

theorem homogeneous (p : 0 < t) (ξ : P₀) (i : Fin (n+1)) :
    theta ξ t 0 ^ n * ratio ξ t ^ i.val = basisTerm ξ t i := by
  have a : i.rev.val+i.val = n := by rw [Fin.val_rev];omega
  rw [basisTerm,← even_ratio p ξ,mul_pow,← mul_assoc,← pow_add,a]

theorem restore (p : 0 < t) (y : Rows S n) (ξ : P₀) :
    liftTo S (theta ξ t 0) ^ n * put (liftTo S (ratio ξ t)) (plain y) =
      ∑ i, C (y i) * liftTo S (basisTerm ξ t i) := by
  rw [plain,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,put_C,map_pow,put_X,mul_left_comm,← map_pow,← map_pow,← map_mul,homogeneous p]

end
end EPI.Elliptic.Binary
