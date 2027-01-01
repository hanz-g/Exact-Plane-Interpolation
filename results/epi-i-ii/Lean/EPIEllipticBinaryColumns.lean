import EPIEllipticBinaryPowers

/-! The n+1 binary monomials indexed by the odd exponent, with complementary exchange i ↔ n−i. -/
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


def column (K : Type*) [Field K] (t n : ℕ) (i : Fin (n+1)) : ℤ → PowerSeries K :=
  conv (pwr K t 0 i.rev.val) (pwr K t 1 i.val)

theorem paired (q : 0 < t) (i : Fin (n+1)) :
    Coupled t n i.val (column K t n i) (column K t n i.rev) := by
  have e := (power_coupled (K:=K) q 0 i.rev.val).mul (power_coupled q 1 i.val)
  rw [mul_zero,zero_add,mul_one,sub_zero,sub_self,
    show i.rev.val+i.val=n from by rw [Fin.val_rev];omega] at e
  rw [column,column,Fin.rev_rev,conv_comm (pwr K t 0 i.val)]
  exact e

theorem column_eval [CharZero K] (ξ : P₀) (q : 0 < t) (i : Fin (n+1)) :
    fibre ξ (column K t n i) =
      fibre ξ (atom K t 0) ^ i.rev.val * fibre ξ (atom K t 1) ^ i.val := by
  rw [column,fibre_mul _ (power_coupled q _ i.rev.val).decay (power_coupled q _ i.val).decay
    (power_coupled q _ i.val).even, fibre_pwr _ q, fibre_pwr _ q]

end
end EPI.Elliptic.Binary
