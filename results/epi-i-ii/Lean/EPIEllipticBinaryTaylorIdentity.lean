import EPIEllipticBinaryOuterRows

/-! The two-variable Taylor germ is the binary substitution of the base waves at every jet used in the paper. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable [CharZero K]
variable {P : (LaurentSeries K)ˣ} {ξ : PowerSeries K}
    {U : Fin (n+1) → PowerSeries (LaurentSeries K)}
    {Y : PowerSeries (PowerSeries (LaurentSeries K))}


def substitute (ξ : P₀) (t : ℕ) (U : Fin (n+1) → PowerSeries L₀) (j : ℕ) :=
  ∑ i, C (coeff j (basisTerm ξ t i)) * U i

omit [CharZero K] in
theorem substitute_coeff (ξ : P₀) (t : ℕ) (U : Fin (n+1) → PowerSeries L₀)
    (j k : ℕ) : coeff k (substitute ξ t U j) =
      ∑ i, coeff k (U i) * coeff j (basisTerm ξ t i) := by
  rw [substitute,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul,mul_comm]

theorem Expansion.taylor (a : Expansion N P A U) (p : 0 < t)
    (s : Represents n N P (includePS K ξ) (pack t A) Y) (j : ℕ) (e : j ≤ n) :
    coeff j Y = substitute ξ t U j := by
  apply PowerSeries.ext
  intro k
  rw [substitute_coeff]
  apply (outer p s j e k).unique
  exact hasSum_sum (s:=Finset.univ) fun i _ =>
    (a i k).mul_right (coeff j (basisTerm ξ t i))

end
end EPI.Elliptic.Binary
