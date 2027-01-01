import EPI.CollisionIntrinsic

/-! Local parameters ξtᵃ in the complete edition of Paper II §5. Each center may have a different positive exponent and a different nonzero leading scalar. -/
namespace EPI.Collision
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
  {J : ∀ j, Layer K j →ₗ[K] Z} {k j : ℕ}

structure Scale (K : Type*) [Field K] where
  rate : ℕ
  positive : 0 < rate
  unit : K
  nonzero : unit ≠ 0

namespace Scale
variable (s : Scale K)

def speed : K := if s.rate = 1 then s.unit else 0

def series (E : ℕ → V →ₗ[K] Z) (d : ℕ) : V →ₗ[K] Z :=
  if s.rate ∣ d then s.unit^(d/s.rate) • E (d/s.rate) else 0

theorem constant (E : ℕ → V →ₗ[K] Z) : s.series E 0 = E 0 := by
  simp [series]

theorem linear (E : ℕ → V →ₗ[K] Z) : s.series E 1 = s.speed • E 1 := by
  by_cases h : s.rate = 1
  · simp [series,speed,h]
  · simp [series,speed,Nat.dvd_one,h]

variable {W : Type*} [AddCommGroup W] [Module K W] (E : ℕ → V →ₗ[K] Z) (π : Z →ₗ[K] W)

theorem early (h : ∀ d < j, ∀ x, π (E d x) = 0) (d : ℕ) (hd : d < j*s.rate) (x : V) :
    π (s.series E d x) = 0 := by
  unfold series
  split
  · rw [LinearMap.smul_apply,map_smul,h _ ((Nat.div_lt_iff_lt_mul s.positive).mpr hd),smul_zero]
  · simp

theorem shifted (j d : ℕ) (x : V) :
    π (s.series E (d+j*s.rate) x) =
      s.unit^j • s.series (fun i => π.comp (E (i+j))) d x := by
  have le : s.rate ∣ j*s.rate := dvd_mul_left _ _
  by_cases e : s.rate ∣ d
  · rw [series,series,ite_eq_left ((Nat.dvd_add_iff_left le).mp e),ite_eq_left e,
      Nat.add_mul_div_right _ _ s.positive,LinearMap.smul_apply,LinearMap.smul_apply,
      map_smul,comp_apply,← mul_smul,pow_add,mul_comm]
  · rw [series,series,ite_eq_right (mt (Nat.dvd_add_left le).mp e),ite_eq_right e]
    simp

theorem rescale_row (h : ∀ d < j, ∀ x, π (E d x) = 0) (x : V) (c : W →ₗ[K] K) :
    rowSeries (s.series E) x (c.comp π) =
      (PowerSeries.X ^ (j*s.rate) * PowerSeries.C (s.unit^j)) *
        rowSeries (s.series (fun d => π.comp (E (d+j)))) x c := by
  rw [row_shift _ _ (s.early E π h),mul_assoc]
  congr 1
  ext n
  rw [PowerSeries.coeff_C_mul,row_coeff,row_coeff,comp_apply,s.shifted,map_smul,smul_eq_mul]

end Scale

end
end EPI.Collision
