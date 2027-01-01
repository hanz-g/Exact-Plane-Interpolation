import EPI.MarkedCenter
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A cuspidal cubic specialization in the very same polynomial and jet
coordinates. In degree D the trace misses the exponent 3D−1. -/
namespace EPI.Cubic
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet BiranII
noncomputable section
set_option autoImplicit false

variable (K : Type*) [Field K]

def curve : R K := X 1 - X 0 ^ 3

def restrict : R K →ₐ[K] Polynomial K :=
  aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else Polynomial.X ^ 3)

theorem restrict_C (a : K) : restrict K (C a) = Polynomial.C a :=
  aeval_C _ _

theorem restrict_x : restrict K (X 0) = Polynomial.X :=
  aeval_X _ _

theorem restrict_y : restrict K (X 1) = Polynomial.X ^ 3 :=
  aeval_X _ _

theorem restrict_curve : restrict K (curve K) = 0 := by
  rw [curve,map_sub,map_pow,restrict_y,restrict_x,sub_self]

theorem curve_degree : (curve K).totalDegree = 3 := by
  rw [curve,sub_eq_add_neg,totalDegree_add_eq_right_of_totalDegree_lt]
  · rw [totalDegree_neg,totalDegree_X_pow]
  · rw [totalDegree_neg,totalDegree_X_pow,totalDegree_X];decide

theorem curve_ne_zero : curve K ≠ 0 := by
  intro h
  have := curve_degree K
  rw [h,totalDegree_zero] at this
  contradiction

variable {K}

theorem curve_cancel {f g : R K} (h : curve K * f = curve K * g) : f = g :=
  mul_left_cancel₀ (curve_ne_zero K) h

theorem drop_degree {D : ℕ} {f : R K} (hf : f ≠ 0)
    (hd : (curve K * f).totalDegree ≤ D) : 3 + f.totalDegree ≤ D := by
  rwa [totalDegree_mul_of_isDomain (curve_ne_zero K) hf,curve_degree] at hd

theorem divisible_difference (f : R K) :
    curve K ∣ f - Polynomial.aeval (X 0 : R K) (restrict K f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [restrict_C,Polynomial.aeval_C]
    exact dvd_zero _ |>.trans (dvd_of_eq (sub_self (C a)).symm)
  | add f g hf hg =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul,map_mul]
    have h : curve K ∣ X i - Polynomial.aeval (X 0 : R K) (restrict K (X i)) := by
      fin_cases i
      · change curve K ∣ X 0 - Polynomial.aeval (X 0 : R K) (restrict K (X 0))
        rw [restrict_x,Polynomial.aeval_X,sub_self]
        exact dvd_zero _
      · change curve K ∣ X 1 - Polynomial.aeval (X 0 : R K) (restrict K (X 1))
        rw [restrict_y,map_pow,Polynomial.aeval_X]
        exact dvd_refl _
    let g := Polynomial.aeval (X 0 : R K) (restrict K f)
    let y := Polynomial.aeval (X 0 : R K) (restrict K (X i))
    rw [show f * X i - g*y = (f-g)*X i + g*(X i-y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right h _)

theorem curve_dvd (f : R K) : curve K ∣ f ↔ restrict K f = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [map_mul,restrict_curve,zero_mul]
  · intro h
    simpa only [h,map_zero,sub_zero] using divisible_difference f

theorem restrict_polynomial {d : ℕ} (c : Lower K d) :
    restrict K (polynomial K d c) = ∑ t : Fin d, ∑ i : Fin (t.val+1),
      Polynomial.C (c t i) * Polynomial.X ^ (i.val + 3*i.rev.val) := by
  rw [polynomial_apply]
  simp only [map_sum,map_mul,map_pow,restrict_C,restrict_x,restrict_y,pow_add,pow_mul,mul_assoc]

theorem restrict_shape {D : ℕ} {f : R K} (h : f.totalDegree ≤ D) :
    (restrict K f).natDegree ≤ 3*D ∧
      (0 < D → (restrict K f).coeff (3*D-1) = 0) := by
  have hr : f ∈ LinearMap.range (polynomial K (D+1)) := by
    rw [polynomial_range,mem_restrictTotalDegree]
    exact h
  obtain ⟨c,rfl⟩ := hr
  rw [restrict_polynomial]
  constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    apply (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    have := rev_total i
    omega
  · intro hD
    simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun i _ => ?_
    have := rev_total i
    split
    · omega
    · rfl

end
end EPI.Cubic
