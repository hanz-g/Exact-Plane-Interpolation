import EPIEllipticBinaryExchange

/-! The constant fibre coordinate has Fourier mass one at zero. -/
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


def spike (K : Type*) [Field K] (d : ℤ) : PowerSeries K := if d = 0 then 1 else 0

theorem conv_comm (f g : ℤ → P₀) : conv f g = conv g f := by
  funext d
  let e : ℤ ≃ ℤ := ⟨fun j => d-j,fun j => d-j,fun j => sub_sub_cancel d j,fun j => sub_sub_cancel d j⟩
  rw [conv,conv,← e.tsum_eq]
  apply tsum_congr
  intro i
  change f (d-i) * g (d-(d-i)) = _
  rw [sub_sub_cancel,mul_comm]

theorem spike_decay : Decay (spike K) := by
  intro r
  apply (Set.finite_singleton (0:ℤ)).subset
  intro d h
  by_contra e
  exact h (by simp [spike,show d ≠ 0 from e])

theorem spike_slide (t : ℕ) : Slide t 0 (spike K) (spike K) := by
  intro d
  by_cases h : d = 0 <;> simp [spike,h]

theorem spike_value [CharZero K] (ξ : P₀) : fibre ξ (spike K) = 1 := by
  unfold fibre twice
  rw [tsum_eq_single (0:ℤ) (by intro i e; simp [spike,e])]
  rw [show spike K 0 = 1 by simp [spike],map_one,one_mul]
  change half K * 2 = _
  rw [mul_two,half_add]

end
end EPI.Elliptic.Binary
