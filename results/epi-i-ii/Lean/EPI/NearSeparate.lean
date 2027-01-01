import EPI.NearDirections

/-! Separate the three divisibilities in a row without assuming that
distinct homogeneous linear factors generate the unit ideal. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)

theorem join_power {p q : R K} (r : Prime q) (h : ¬q ∣ p)
    (a : p ∣ f) (b : q^n ∣ f) : p*q^n ∣ f := by
  obtain ⟨t,rfl⟩ := a
  exact mul_dvd_mul_left p (r.pow_dvd_of_dvd_mul_left n h b)

theorem product_dvd (n m j : ℕ) :
    A o^n * (B o^m * D o^j) ∣ f ↔ A o^n ∣ f ∧ B o^m ∣ f ∧ D o^j ∣ f := by
  rw [← mul_assoc]
  constructor
  · intro t
    have r := dvd_of_mul_right_dvd t
    exact ⟨dvd_of_mul_right_dvd r,dvd_of_mul_left_dvd r,dvd_of_mul_left_dvd t⟩
  rintro ⟨t,u,v⟩
  have h := join_power (primeB o) (fun z => not_BA o ((primeB o).dvd_of_dvd_pow z)) t u
  exact join_power (primeD o) ((primeD o).not_dvd_mul
    (fun z => not_DA o ((primeD o).dvd_of_dvd_pow z))
    (fun z => not_DB o ((primeD o).dvd_of_dvd_pow z))) h v

theorem divisor_ne (w : Orders) (i : ℕ) : w.divisor o i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (primeA o).ne_zero) (mul_ne_zero
    (pow_ne_zero _ (primeB o).ne_zero) (pow_ne_zero _ (primeD o).ne_zero))

theorem divisor_degree (w : Orders) (i : ℕ) : (w.divisor o i).totalDegree = w.deg i :=
  (w.homogeneous o i).totalDegree (divisor_ne o w i)

theorem separate (w : Orders) (h : w.l ≤ j) :
    w.divisor o (j-w.l) ∣ f ↔ A o^(w.l+w.p-j) ∣ f ∧
      B o^(w.l+w.q-j) ∣ f ∧ D o^(w.l+w.r-j) ∣ f := by
  have v (u : ℕ) : w.l+u-j = u-(j-w.l) := by omega
  rw [v,v,v]
  exact product_dvd o _ _ _

end
end EPI.Adjoint.Near
