import EPI.CobleDegree

/-! A signed plane Riemann–Roch lower bound by counting jets. Negative multiplicities cost zero conditions. The sum for Z and Z+K has the one extra dimension needed for the norm argument. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module BiranII

instance sections_finite (v : Ten → K × K) (a : Div) :
    Module.Finite K (sections v a) :=
  Module.Finite.equiv (systemEquiv (ordersOf a) v a.1.toNat)

theorem cast_tri (d : ℕ) : (2:ℤ)*tri d = (d:ℤ)*(d+1) := by
  exact_mod_cast tri_double d

theorem jet_cost (t : ℤ) : 2*(tri t.toNat : ℤ) ≤ t^2+t := by
  rw [cast_tri]
  rcases le_or_gt 0 t with h|h
  · rw [Int.toNat_of_nonneg h]
    exact le_of_eq (by ring)
  rw [Int.toNat_of_nonpos h.le]
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ -t by omega) (show 0 ≤ -t-1 by omega)]

theorem total_cost (a : Div) :
    2*(jetLength (ordersOf a) : ℤ) ≤ (∑ i, a.2 i ^ 2) + ∑ i, a.2 i := by
  rw [jetLength,Nat.cast_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => jet_cost (a.2 i)

theorem signed_lower (v : Ten → K × K) (d : 0 ≤ a.1) :
    2 + norm a - Kdot a ≤ 2*(finrank K (sections v a):ℤ) := by
  rw [sections,system_dimension,norm_formula,k_formula]
  have p := space_lower (ordersOf a) v (a.1.toNat+1)
  have q := total_cost a
  have e := cast_tri (a.1.toNat+1)
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg d] at e
  have t : (a.1+1)*(a.1+1+1) = a.1^2 + 3*a.1 + 2 := by ring
  omega

theorem two_spaces (v : Ten → K × K) {z : Div} (d : 3 ≤ z.1) (h : Kdot z = 0) :
    2 + norm z ≤ (finrank K (sections v z) : ℤ) + finrank K (sections v (z+canonical)) := by
  have u := signed_lower v (show 0 ≤ z.1 by omega)
  have w := signed_lower v (show 0 ≤ (z+canonical).1 from show 0 ≤ z.1 + -3 by omega)
  rw [h] at u
  unfold Kdot at h
  rw [norm_add,Kdot,pair_add,h,canonical_square,show norm canonical = -1 from canonical_square] at w
  omega

end
end EPI.Incidence.Coble
