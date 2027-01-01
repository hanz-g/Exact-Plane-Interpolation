import EPIEllipticBinaryCompanion

/-! Expand a homogeneous form in the companion shifted by a multiple of the distinguished section. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

variable {S : Type*} [Field S]
local notation "B₀" => PowerSeries S
variable {a u v : PowerSeries S} {x y : Rows S n}
variable {M G : PowerSeries (PowerSeries S)} (δ : PowerSeries S) {d : ℕ}


def shifted (δ : B₀) (x : Rows S n) : Polynomial B₀ :=
  ∑ j ∈ Finset.range (n+1), Polynomial.X ^ j * (1+Polynomial.C δ * Polynomial.X)^(n-j) *
    Polynomial.C (fromTop x j)

theorem shifted_degree (x : Rows S n) : (shifted δ x).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [Finset.mem_range] at hi
  apply (Polynomial.natDegree_mul_C_le _ _).trans
  apply Polynomial.natDegree_mul_le.trans
  have a : (1 + Polynomial.C δ * Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le)
  rw [Polynomial.natDegree_X_pow]
  have b := Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (n-i) a)
  omega

def reframe (δ : B₀) (n : ℕ) : Rows S n →ₗ[S] Rows S n where
  toFun x i := (shifted δ x).coeff (n-i.val)
  map_add' x y := by
    funext i
    simp only [shifted,fromTop,Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib,Polynomial.coeff_add]
  map_smul' r x := by
    funext i
    simp only [shifted,fromTop,Pi.smul_apply,smul_eq_C_mul,map_mul,RingHom.id_apply,
      Polynomial.finsetSum_coeff,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm,Polynomial.coeff_C_mul]

theorem fromTop_reframe (x : Rows S n) {j : ℕ} (h : j ≤ n) :
    fromTop (reframe δ n x) j = (shifted δ x).coeff j := by
  change (shifted δ x).coeff (n-(n-j)) = _
  rw [Nat.sub_sub_self h]

end
end EPI.Elliptic.Binary
