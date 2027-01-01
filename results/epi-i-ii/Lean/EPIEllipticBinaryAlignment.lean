import EPIEllipticBinaryFixedDirection

/-! The aligned coefficients are a linear function of all input sections in one common frame. -/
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

variable {S : Type*} [Field S]
variable (a u v : PowerSeries S) (x y : Rows S n)

theorem aligned_add :
    aligned a u v (x+y) = aligned a u v x + aligned a u v y := by
  simp only [aligned,fromTop,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]

theorem aligned_smul (r : S) :
    aligned a u v (r • x) = Polynomial.C (C r) * aligned a u v x := by
  simp only [aligned,fromTop,Pi.smul_apply,smul_eq_C_mul,map_mul]
  rw [mul_left_comm (Polynomial.C (C r))]
  apply congrArg (Polynomial.C a * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]

def alignRows (a u v : PowerSeries S) (n : ℕ) : Rows S n →ₗ[S] Rows S n where
  toFun x i := (aligned a u v x).coeff i.val
  map_add' x y := by
    funext i
    rw [aligned_add,Polynomial.coeff_add,Pi.add_apply]
  map_smul' r x := by
    funext i
    rw [aligned_smul,Polynomial.coeff_C_mul,Pi.smul_apply,RingHom.id_apply,smul_eq_C_mul]

end
end EPI.Elliptic.Binary
