import BiranIIFinitePlane
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Compact-uniform transport: the integer approximations to the incoming
    Euclidean norm from the two adjacent triangular lengths. -/
namespace BiranII
noncomputable section
variable {ι : Type*} [Fintype ι]

def radius (x : ι → ℝ) : ℝ := Real.sqrt (∑ i, (x i)^2)
def realOrders (n : ι → ℕ) : ι → ℝ := fun i => (n i : ℝ)
def seamError (ι : Type*) [Fintype ι] : ℝ := (Real.sqrt (Fintype.card ι) + 1) / 2

theorem radius_nonneg (x : ι → ℝ) : 0 ≤ radius x := Real.sqrt_nonneg _
theorem radius_sq (x : ι → ℝ) : (radius x)^2 = ∑ i, (x i)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem length_orders (n : ι → ℕ) :
    2*(jetLength n : ℝ) = (radius (realOrders n))^2 + ∑ i, realOrders n i := by
  rw [radius_sq,← Finset.sum_add_distrib,jetLength,Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg (Nat.cast : ℕ → ℝ) (tri_double (n i))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at e
  rw [e,realOrders]
  ring

theorem sum_ge_radius (n : ι → ℕ) :
    radius (realOrders n) ≤ ∑ i, realOrders n i := by
  have h : ∀ i ∈ Finset.univ, 0 ≤ realOrders n i := fun i _ => Nat.cast_nonneg _
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg h,Finset.sum_sq_le_sq_sum_of_nonneg h⟩

theorem sum_le_radius (n : ι → ℕ) :
    ∑ i, realOrders n i ≤ Real.sqrt (Fintype.card ι) * radius (realOrders n) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (realOrders n)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  rw [radius,← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le h

theorem critical_numeric (n : ι → ℕ) {k : ℕ} (h : critical (jetLength n) k) :
    (k:ℝ)*(k+1) ≤ (radius (realOrders n))^2 + ∑ i, realOrders n i ∧
    (radius (realOrders n))^2 + ∑ i, realOrders n i < ((k:ℝ)+1)*(k+2) := by
  rw [← length_orders]
  have l := Nat.mul_le_mul_left 2 h.1
  have r := Nat.mul_lt_mul_of_pos_left h.2 (by decide : 0 < 2)
  rw [tri_double] at l
  rw [tri_double] at r
  exact_mod_cast And.intro l r

end
end BiranII
