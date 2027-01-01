import EPIEllipticBinaryFrameChange

/-! The fibre substitution is a fixed linear map. Thus only univariate coefficient vectors need to be compared. -/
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
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {r u v : PowerSeries S}
variable {ξ : PowerSeries K}
variable {x y : Rows S n}


def render (ξ : P₀) (t n : ℕ) : Rows S n →ₗ[S] Rows S n where
  toFun x j := ∑ i, x i * C (algebraMap L₀ S (coeff j (basisTerm ξ t i)))
  map_add' x y := by funext j; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_mul_assoc]

theorem render_coeff (ξ : P₀) (t : ℕ) (x : Rows S n) (j : Fin (n+1)) :
    render ξ t n x j = coeff j (∑ i, C (x i) * liftTo S (basisTerm ξ t i)) := by
  rw [map_sum]
  simp only [coeff_C_mul,lift_coeff]
  rfl

theorem render_map (S : Type*) [Field S] [Algebra L₀ S] (ξ : P₀) (t : ℕ) (U : Rows L₀ n) :
    render ξ t n (overRows S U) = overRows S (fun j : Fin (n+1) => substitute ξ t U j) := by
  funext j
  change (∑ i, PowerSeries.map _ (U i) * _) =
    PowerSeries.map (algebraMap L₀ S) (substitute ξ t U j)
  rw [substitute,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_C,mul_comm]

end
end EPI.Elliptic.Binary
