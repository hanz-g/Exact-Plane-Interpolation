import EPI.TailAdjoint

/-! I Lemma 11.1. Numerical hypotheses on a prime in the F,F₁ frame. p=FR, q=F₁R, k=KR, v=P_R². -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

structure Prime (p q k v : ℤ) : Prop where
  left : 0 ≤ p
  right : 0 ≤ q
  causal : 0 ≤ v
  even : 2 ∣ v
  genus : k^2-k-2 ≤ v
  plane : 9*v ≤ 2*p*q
  ray : 0 < k → v = 0 → k = 1 ∧ 1 ≤ p
  primitive : p = 0 → 9 ≤ q

variable {p q k v l S h : ℤ}

theorem Prime.positive_left (r : Prime p q k v) (i : 0 < v) : 1 ≤ p := by
  have w := r.plane
  by_contra n
  have u : p = 0 := by have := r.left; omega
  rw [u] at w
  omega

theorem Prime.negative (r : Prime p q k v) (i : 0 < v) (j : k < 0) :
    k^2 ≤ v := by
  by_cases t : k = -1
  · rw [t]
    norm_num
    omega
  have := r.genus
  omega

theorem Prime.positive (r : Prime p q k v) (i : 0 < v) (j : 0 < k) :
    4*k^2 ≤ 9*v ∧ (k-1)^2 ≤ v := by
  have t : 2 ≤ v := by have := r.even; omega
  rcases show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega with e|e|e
  · rw [e]; norm_num; omega
  · rw [e]; norm_num; omega
  · have c : (k-1)^2 ≤ v := by linarith only [e,r.genus]
    exact ⟨by nlinarith only [c,e,mul_self_nonneg (k-3)],c⟩

theorem Prime.hodge (r : Prime p q k v) (u : 0 < l) (w : 0 < S) :
    18*l*S*v ≤ (l*p+S*q)^2 := by
  have y := mul_le_mul_of_nonneg_left r.plane (show 0 ≤ 2*l*S by positivity)
  linarith only [y,sq_nonneg (l*p-S*q)]

theorem Prime.null (r : Prime p q k v) (u : 0 < l) (w : 0 < S)
    (a : Adjoint l S h) (z : v = 0) : 3*h*k ≤ l*p+S*q := by
  have x := mul_nonneg u.le r.left
  have y := mul_nonneg w.le r.right
  have t := a.1
  rw [mul_comm 3,← abs_of_pos (show 0 < (3:ℤ) by decide),← abs_mul,abs_le] at t
  rcases lt_trichotomy k 0 with j|j|j
  · have g := r.genus
    have c : k = -1 := by nlinarith [sq_nonneg (k+1)]
    by_cases b : p = 0
    · linarith only [show 3*h*k = -3*h by rw [c]; ring,x,a.2.1,mul_le_mul_of_nonneg_left (r.primitive b) w.le]
    · have d : 1 ≤ p := by have := r.left; omega
      rw [c]
      linarith only [mul_le_mul_of_nonneg_left d u.le,y,t]
  · rw [j,mul_zero]
    exact add_nonneg x y
  · obtain ⟨g,m⟩ := r.ray j z
    rw [g]
    linarith only [mul_le_mul_of_nonneg_left m u.le,y,t]

end
end EPI.Tail
