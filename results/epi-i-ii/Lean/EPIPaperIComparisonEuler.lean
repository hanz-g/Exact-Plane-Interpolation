import EPI.FastCurvePair
import EPI.GenericOrder

/-! The signed Euler characteristic on the ten-point lattice. The
jet lower bound remains valid for negative exceptional coefficients. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open FastCurve Cusp BiranII EPIShared.ActualAtSitesMatrix
variable {D T : Div}

def euler (D : Div) : ℤ := 1 + (norm D - Kdot D) / 2

theorem euler_sub (T U : Div) (g : ℤ) (h : norm U + Kdot U = 2*g) :
    euler (T-U) = euler T - pair T U + g := by
  rw [sub_eq_add_neg,euler,euler,norm_add,norm_neg,neg_pair]
  have k : Kdot (T + -U) = Kdot T - Kdot U := by rw [Kdot,pair_add,pair_neg];rfl
  rw [k]
  omega

theorem euler_fast (T : Div) : euler (T-fast) = euler T - pair T fast + 1 := by
  have h := FastCurve.numbers.2.1
  simp only [Prod.mk.injEq] at h
  exact euler_sub _ _ _ (by omega)

theorem euler_slow (T : Div) : euler (T-slow) = euler T - pair T slow := by
  have h := FastCurve.numbers.2.2
  simp only [Prod.mk.injEq] at h
  exact (euler_sub T slow 0 (by omega)).trans (add_zero _)

theorem tri_int (j : ℕ) : 2 * (tri j : ℤ) = (j : ℤ)*(j+1) := by
  exact_mod_cast tri_double j

theorem jet_euler (d : 0 ≤ D.1) :
    euler D ≤ (tri (D.1.toNat+1) : ℤ) - jetLength (ordersOf D) := by
  have le (j : ℤ) : 2 * (tri j.toNat : ℤ) ≤ j^2 + j := by
    rw [tri_int]
    by_cases h : 0 ≤ j
    · rw [Int.toNat_of_nonneg h]; exact le_of_eq (by ring)
    · rw [Int.toNat_of_nonpos (by omega)]
      simp only [Nat.cast_zero,zero_mul]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show j ≤ 0 by omega)
        (show j+1 ≤ 0 by omega)]
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => le (D.2 i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at s
  have l := tri_int (D.1.toNat+1)
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg d] at l
  rw [euler,norm_formula,k_formula,jetLength,Nat.cast_sum]
  unfold ordersOf
  have eq : 2 * (tri (D.1.toNat+1) : ℤ) = D.1^2 + 3*D.1 + 2 := by rw [l];ring
  omega

end
end EPI.Incidence.Coble.TwoWeights
