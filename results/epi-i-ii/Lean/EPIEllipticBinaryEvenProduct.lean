import EPIEllipticBinaryFibreSum

/-! Multiplication in the even Laurent algebra uses the same convolution as on the unquotiented torus. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "P₀" => PowerSeries K
local notation "P₁" => PowerSeries (PowerSeries K)


theorem twice_mul (x : P₁) (a : Decay f) (b : Decay g) (u : ∀ d, g (-d) = g d) :
    twice x f * twice x g = twice x (conv f g) + twice x (conv f g) := by
  have h := sum_conv x a b
  have t := ((Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)).hasSum_iff).mpr h
  apply (double_sum x a).mul_eq (double_sum x b)
  apply (h.add t).congr_fun
  rintro ⟨i,j⟩
  symm
  change C (f i * g j) * tr x (i+j) + C (f i * g (-j)) * tr x (i+ -j) =
    C (f i) * tr x i * (C (g j) * tr x j)
  rw [u,← sub_eq_add_neg,← mul_add,← tr_mul,map_mul]
  ring

variable [CharZero K]

def half (K : Type*) [Field K] : PowerSeries (PowerSeries K) :=
  C (C (2:K)⁻¹)

theorem half_add : half K + half K = 1 := by
  rw [half,← map_add,← map_add,← two_mul,mul_inv_cancel₀ (by norm_num),map_one,map_one]

def fibre (ξ : P₀) (f : ℤ → P₀) := half K * twice (X+C ξ) f

theorem fibre_mul (ξ : P₀) (a : Decay f) (b : Decay g) (u : ∀ d, g (-d) = g d) :
    fibre ξ (conv f g) = fibre ξ f * fibre ξ g := by
  have e := twice_mul (X+C ξ) a b u
  unfold fibre
  rw [mul_mul_mul_comm,e,mul_add,← add_mul,← mul_add,half_add,mul_one]

end
end EPI.Elliptic.Binary
