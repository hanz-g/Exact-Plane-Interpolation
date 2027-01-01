import EPI.AdjointWeight

/-! Witness the first ordinary Taylor component which has minimal weighted
order. This fixes the leading term even when several components have equal weight. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K : Type*} [Field K] {n k m d r : ℕ} {f g u v : R K}

variable {l : R K} {p : K × K}

def Exact (l : R K) (n : ℕ) (f : R K) := Weight l n f ∧ ¬Weight l (n+1) f

theorem Exact.first (h : Exact l n f) :
    ∃ i, i ≤ n ∧ ¬l^(n+1-i) ∣ top i f ∧ ∀ j, j < i → l^(n+1-j) ∣ top j f := by
  classical
  obtain ⟨_,b⟩ := h
  rw [Weight,not_forall] at b
  refine ⟨Nat.find b,?_,Nat.find_spec b,fun j h => not_not.mp (Nat.find_min b h)⟩
  by_contra! t
  have e := Nat.find_spec b
  rw [Nat.sub_eq_zero_of_le t,pow_zero] at e
  exact e (one_dvd _)

theorem exact_power_mul (p : l = 0 ∨ Prime l) (a : l^n ∣ f) (b : l^m ∣ g)
    (x : ¬l^(n+1) ∣ f) (y : ¬l^(m+1) ∣ g) : ¬l^(n+m+1) ∣ f*g := by
  rcases p with rfl|p
  · rw [zero_pow (Nat.succ_ne_zero _),zero_dvd_iff] at x y ⊢
    exact mul_ne_zero x y
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ p.ne_zero)] at x y
  rw [mul_mul_mul_comm,← pow_add,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ p.ne_zero)]
  exact fun t => (p.dvd_or_dvd t).elim x y

theorem higher_term {i j : ℕ} (a : Weight l n f) (b : Weight l m g)
    (x : ∀ k, k < i → l^(n+1-k) ∣ top k f)
    (y : ∀ k, k < j → l^(m+1-k) ∣ top k g)
    (s : ℕ × ℕ) (h : s.1+s.2 = i+j) (e : s ≠ (i,j)) :
    l^(n+m+1-(i+j)) ∣ top s.1 f * top s.2 g := by
  by_cases c : s.1 < i
  · have z := mul_dvd_mul (x _ c) (b s.2)
    rw [← pow_add] at z
    exact dvd_trans (pow_dvd_pow _ (by omega)) z
  have r : s.2 < j := by
    by_contra! t
    exact e (Prod.ext (by omega) (by omega))
  have z := mul_dvd_mul (a s.1) (y _ r)
  rw [← pow_add] at z
  exact dvd_trans (pow_dvd_pow _ (by omega)) z

end
end EPI.Adjoint
