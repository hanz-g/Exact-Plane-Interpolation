import EPIEllipticBinaryChartEquiv

/-! An affine change of fibre variable preserves the degree bound, including when its slope is not a unit. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)
variable [CharZero K]
variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

variable (c : RegularPeriod s n)

variable {a u v : PowerSeries S} {x y : Rows S n} {d : ℕ}

theorem plain_coeff (x : Rows S n) (i : Fin (n+1)) :
    (plain x).coeff i.val = x i := by
  rw [plain,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro j _ h
  rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (fun e => h (Fin.ext e.symm))]

theorem plain_degree (x : Rows S n) : (plain x).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  omega

theorem aligned_degree (a u v : PowerSeries S) (x : Rows S n) :
    (aligned a u v x).natDegree ≤ n := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [Finset.mem_range] at hi
  refine (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
  have w : (Polynomial.C u + Polynomial.C v * Polynomial.X).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
  simpa only [mul_one] using (Nat.mul_le_mul_left i w).trans
    (show i * 1 ≤ n by omega)

end
end EPI.Elliptic.Binary
