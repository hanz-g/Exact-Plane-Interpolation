import EPIPaperIMovingMarkDivision
import EPI.PlaneBlowupTransform

/-! Both affine charts of the blowup at a moving point. Over any
commutative base the standard strict transform gives an explicit
division with remainder in the ideal of the base jets. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open Smoothing hiding ray
open Bridge Seam PlaneBlowup EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {A : Type*} [CommRing A] {d : A} {m : ℕ}

def moving (z : A × A) (i : Fin 2) : Bin A →+* Bin A :=
  (polarMap i).comp (atPoint (markCoordinate z))

theorem moving_C (z : A × A) (i : Fin 2) (r : A) : moving z i (C r) = C r := by
  rw [moving,RingHom.comp_apply,atPoint_C,polarMap_C]

theorem moving_X (z : A × A) (i j : Fin 2) :
    moving z i (X j) = X 0 * ray i (X 1) j + C (markCoordinate z j) := by
  rw [moving,RingHom.comp_apply,atPoint_X,map_add,polarMap_X,polarMap_C]

theorem polar_term (i : Fin 2) (e : Fin 2 →₀ ℕ) (r : A) :
    polarMap i (monomial e r) = C r * X 0 ^ e.degree * X 1 ^ e i.rev := by
  have h : monomial e r = C r * X 0 ^ e 0 * X 1 ^ e 1 := by
    rw [C_mul_X_pow_eq_monomial,← monomial_add_single]
    exact congrArg (fun u => monomial u r) (index_eta e).symm
  rw [h,map_mul,map_mul,polarMap_C,map_pow,map_pow,polarMap_X,polarMap_X,degree_eq,pow_add]
  fin_cases i <;> simp [ray,mul_pow] <;> ring

theorem polar_error (i : Fin 2) (g : Bin A)
    (h : ∀ e : Fin 2 →₀ ℕ, e.degree < m → d ∣ g.coeff e) :
    C d ∣ polarMap i g - X 0 ^ m * cut i m g := by
  conv_rhs => lhs; rw [g.as_sum,map_sum]
  rw [cut,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro e _
  rw [polar_term]
  by_cases l : e.degree < m
  · have u := map_dvd (C (σ := Fin 2)) (h e l)
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left u _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left u _) _) _)
  · rw [show (X 0 : Bin A)^e.degree = X 0 ^ m * X 0 ^ (e.degree-m) by
          rw [← pow_add,Nat.add_sub_of_le (le_of_not_gt l)]]
    convert dvd_zero (C d : Bin A) using 1
    ring

end
end EPI.Incidence.Coble.TwoWeights
