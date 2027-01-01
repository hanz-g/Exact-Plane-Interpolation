import EPI.ImageResult

/-! The quadratic valuation ring embeds faithfully into the characteristic-zero realization. A nonzero second digit already excludes zero on the lift. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

open QuadraticAlgebra

theorem norm_zero {z : k} (e : norm z = 0) : z = 0 := by
  have h : ∀ a b : ZMod 13, a*a - 2*b*b = 0 → a = 0 ∧ b = 0 := by decide +kernel
  have t : z.re*z.re - 2*z.im*z.im = 0 := by
    simpa [norm_def,pow_two,mul_assoc] using e
  exact QuadraticAlgebra.ext (h _ _ t).1 (h _ _ t).2

theorem is_unit {z : O} (e : red z ≠ 0) : IsUnit z :=
  (unit_iff z).mpr (mt norm_zero e)

theorem div_thirteen {z : O} (e : realize z = 0) : (13:O) ∣ z := by
  rw [← first]
  by_contra h
  exact ((is_unit h).map realize).ne_zero e

theorem realize_zero {z : O} (e : realize z = 0) : z = 0 := by
  apply complete.sep
  intro n
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    obtain ⟨w,rfl⟩ := div_thirteen e
    rw [map_mul,map_ofNat] at e
    rw [pow_succ']
    exact mul_dvd_mul_left (13:O)
      (ih ((mul_eq_zero.mp e).resolve_left (by norm_num)))

theorem realize_injective : Function.Injective realize := by
  intro a b e
  exact sub_eq_zero.mp (realize_zero (by rw [map_sub,e,sub_self]))

end
end EPI.Incidence.Coble
