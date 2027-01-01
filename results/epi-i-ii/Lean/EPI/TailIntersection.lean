import EPI.TailProjection

/-! I Lemma 11.1, prime intersection of B-K. The last branch completes a square over integers and uses no square roots. -/

namespace EPI.Tail
noncomputable section
set_option autoImplicit false
open Finset

variable {p q k v l S h : ℤ}

private theorem from_square {x y : ℤ} (z : 0 ≤ y) (a : x^2 ≤ y^2) : x ≤ y := by
  by_contra! e
  nlinarith only [z,e,mul_pos (sub_pos.mpr e) (show 0 < x+y by omega),a]

theorem Prime.completed (r : Prime p q k v) (w : 0 < S) (z : 0 < v)
    (u : 0 < h) (j : 0 < k) (f : h^2+6*S*h ≤ 2*l*S) :
    3*h*k ≤ l*p+S*q := by
  have b := r.positive_left z
  have e := r.positive z j
  have t : 9*(k-1)^2 ≤ 2*p*q := by linarith only [e.2,r.plane]
  have g := mul_le_mul_of_nonneg_left t (show 0 ≤ 4*h^2*S^2 by positivity)
  have y : 2*S*(3*h*(k-1)) ≤ h^2*p+2*S^2*q := by
    apply from_square
    · have := r.right
      positivity
    · linarith only [g,sq_nonneg (h^2*p-2*S^2*q)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*S by positivity)
  linarith only [y,mul_le_mul_of_nonneg_right f r.left,
    mul_le_mul_of_nonneg_left b (show 0 ≤ 6*S*h by positivity)]

theorem Prime.intersection (r : Prime p q k v) (u : 0 < l) (w : 0 < S)
    (a : Adjoint l S h) : 3*h*k ≤ l*p+S*q := by
  rcases r.causal.eq_or_lt with z|z
  · exact r.null u w a z.symm
  have e := r.hodge u w
  have t := add_nonneg (mul_nonneg u.le r.left) (mul_nonneg w.le r.right)
  rcases le_or_gt (h*k) 0 with j|j
  · linarith only [j,t]
  rcases mul_pos_iff.mp j with ⟨i,m⟩|⟨i,m⟩
  · rcases a.2.2.2 with q|q|q
    · omega
    · have y := mul_le_mul_of_nonneg_right q (sq_nonneg k)
      have b := mul_le_mul_of_nonneg_left (r.positive z m).1 (show 0 ≤ 2*l*S by positivity)
      apply from_square t
      linarith only [y,b,e]
    · exact r.completed w z i m q
  · have y := mul_le_mul_of_nonneg_right a.2.2.1.le (sq_nonneg k)
    have b := mul_le_mul_of_nonneg_left (r.negative z m) (show 0 ≤ 2*l*S by positivity)
    apply from_square t
    linarith only [y,b,e]

theorem adjoint_nef_big (u : 0 < l) (w : 0 < S) (a : Adjoint l S h) :
    0 < 2*l*S - h^2 ∧ ∀ p q k v, Prime p q k v → 0 ≤ l*p+S*q - 3*h*k :=
  ⟨sub_pos.mpr a.2.2.1,fun _ _ _ _ r => sub_nonneg.mpr (r.intersection u w a)⟩

end
end EPI.Tail
