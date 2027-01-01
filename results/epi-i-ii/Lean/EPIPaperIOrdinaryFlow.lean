import EPIPaperIOrdinaryBracket

/-! A tangent derivation on a curve restricts to a multiple of differentiation in any regular parameter. One bracket removes a dimension. -/
namespace EPI.MovingZero
noncomputable section
set_option autoImplicit false
open Filter Module LinearMap
variable {K : Type*} [Field K] {X : Type*}
  {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]


open BiranII
variable {H : Type*} [AddCommGroup H] [Module K H]
  {J : Type*} [AddCommGroup J] [Module K J] {k e a : ℕ}


open PowerSeries

variable {R : Type*} [CommRing R] [Algebra K R]
    {ρ : R →ₐ[K] PowerSeries K} {D : R →ₗ[K] R}

structure IntegralArc (D : R →ₗ[K] R) (ρ : R →ₐ[K] PowerSeries K) : Prop where
  faithful : Function.Injective ρ
  tangent : ∃ c : PowerSeries K, c ≠ 0 ∧ ∀ x, ρ (D x) = c * derivative (ρ x)

def shear (D : R →ₗ[K] R) (s : R) : R →ₗ[K] R :=
  (LinearMap.mulLeft K s).comp D - LinearMap.mulRight K (D s)

theorem shear_self (D : R →ₗ[K] R) (s : R) : shear D s s = 0 := sub_self _

theorem IntegralArc.shear_order (h : IntegralArc D ρ) {x : R} {m : ℕ}
    (r : PowerSeries.X ^ m ∣ ρ x) (s : R) :
    PowerSeries.X ^ (m-1) ∣ ρ (shear D s x) := by
  obtain ⟨c,_,f⟩ := h.tangent
  change _ ∣ ρ (s * D x - x * D s)
  rw [map_sub,map_mul,map_mul,f]
  exact (((divided_order r).mul_left c).mul_left _).sub
    (((pow_dvd_pow _ (Nat.sub_le m 1)).trans r).mul_right _)

theorem IntegralArc.zero [CharZero K] (h : IntegralArc D ρ) {s x : R}
    (u : constantCoeff (ρ s) ≠ 0) (z : constantCoeff (ρ x) = 0)
    (e : shear D s x = 0) : x = 0 := by
  obtain ⟨c,g,f⟩ := h.tangent
  have v := congrArg ρ e
  change ρ (s * D x - x * D s) = ρ 0 at v
  rw [map_sub,map_mul,map_mul,f,f,map_zero] at v
  apply h.faithful
  rw [map_zero]
  apply vanishing_ratio u z
  apply mul_left_cancel₀ g
  rw [mul_zero]
  convert v using 1
  ring

end
end EPI.MovingZero
