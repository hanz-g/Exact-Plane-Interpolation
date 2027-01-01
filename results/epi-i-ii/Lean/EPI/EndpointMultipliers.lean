import EPI.EndpointTranslate
import EPI.DirectionsPolynomial

/-! The fixed-order constraints are preserved by coordinate multiplication.
The old highest adjacent row suffices, because the forced divisors are nested. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

open EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {f g : R K} {i : Fin 2} {s u : ℕ}

open EPI.Quartet EPI.Quartet.Cluster
variable (o : Cluster K) (w : Orders) (p : K × K)

theorem nested (a : s ≤ u) : w.divisor o u ∣ w.divisor o s := by
  unfold Orders.divisor
  apply mul_dvd_mul (pow_dvd_pow _ (by omega))
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))

theorem preserve (h : withOrders o p w f) (i : Fin 2) :
    withOrders o p w (X i * f) := by
  refine ⟨Ideal.mul_mem_left _ _ h.1,fun j l b => ?_⟩
  rw [translated_axis]
  apply dvd_add _ (dvd_mul_of_dvd_right (h.2 j l b) _)
  cases j with
  | zero =>
    rw [top_variable_zero]
    exact dvd_zero _
  | succ j =>
    rw [top_variable]
    by_cases e : j < w.l
    · rw [top_suppressed p h.1 e,mul_zero]
      exact dvd_zero _
    apply dvd_mul_of_dvd_right
    exact (nested o w (s:=j-w.l) (by omega)).trans (h.2 _ (le_of_not_gt e) (by omega))

end
end EPI.Endpoint
