import EPI.AdjointConvolution

/-! The ordinary order is the case l = 0. For a nonzero linear form l,
order j at the first center contributes j to the infinitely near valuation. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {l : R K} {p : K × K}

def Weight (l : R K) (n : ℕ) (f : R K) := ∀ j, l^(n-j) ∣ top j f

theorem Weight.mono (a : Weight l n f) (e : m ≤ n) : Weight l m f :=
  fun j => dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right e j)) (a j)

theorem low (l f : R K) : Weight l 0 f := by
  intro j
  rw [Nat.zero_sub,pow_zero]
  exact one_dvd _

theorem weight_zero (l : R K) (n : ℕ) : Weight l n 0 := by
  intro j
  rw [map_zero]
  exact dvd_zero _

theorem Weight.add (a : Weight l n f) (b : Weight l n g) : Weight l n (f+g) := by
  intro j
  rw [map_add]
  exact dvd_add (a j) (b j)

theorem Weight.term (a : Weight l n f) (b : Weight l m g) (i j : ℕ) :
    l^(n+m-(i+j)) ∣ top i f * top j g := by
  have y := mul_dvd_mul (a i) (b j)
  rw [← pow_add] at y
  exact dvd_trans (pow_dvd_pow _ (by omega)) y

theorem Weight.mul (a : Weight l n f) (b : Weight l m g) : Weight l (n+m) (f*g) := by
  intro j
  rw [convolution]
  apply Finset.dvd_sum
  intro i h
  have t := a.term b i.1 i.2
  rw [Finset.mem_antidiagonal.mp h] at t
  exact t

theorem Weight.higher (a : Weight 0 n f) (l : R K) : Weight l n f := by
  intro i
  by_cases z : i < n
  · have b := a i
    rw [zero_pow (by omega : n-i ≠ 0),zero_dvd_iff] at b
    rw [b]
    exact dvd_zero _
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ i),pow_zero]
  exact one_dvd _

end
end EPI.Adjoint
