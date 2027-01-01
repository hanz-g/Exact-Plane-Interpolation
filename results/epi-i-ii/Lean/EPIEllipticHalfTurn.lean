import EPIEllipticFoldEnergy

/-! Integral form of the cost difference under a half turn, including strictness at the excluded endpoint. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

theorem Balanced.height (b : Balanced n h l) : 0 < h :=
  lt_trans (b.positive 0 (by omega)) (b.lt (by omega))

theorem turn_loss (b : Balanced n h l) (p : 2*N = n+h) (a : d ≤ n) (v : ℤ) :
    energy n h N l (v-h) (n-d) (n-d) =
    energy n h N l v d d + 2*n*h*(l d-v) := by
  unfold energy fibreEnergy
  rw [b.reflected a p,Nat.cast_sub a]
  unfold weight
  linear_combination -(n:ℤ)*h*p

theorem cost_lower {x : ℤ} (t : u ≤ x) (a : x < 0) :
    u = x ∨ x^2 < u^2 := by
  rcases t.eq_or_lt with r|r
  · exact Or.inl r
  right
  nlinarith [mul_pos (show 0 < x-u by omega) (show 0 < -x-u by omega)]

theorem shift_odd_energy (b : Balanced n h l) (p : 2*N = n+h) (a : d ≤ n)
    (m : 0 < n) (s : Shift h (v-h) u) (lo : -l d < v) (hi : v ≤ l d) :
    (v = l d ∧ u = v-h) ∨ energy n h N l v d d < energy n h N l u (n-d) (n-d) := by
  have hn : (0:ℤ) < n := by omega
  have p2 : (0:ℤ) < 2*n*h := by have := b.height; positivity
  have bh := b.lt a
  rcases s.odd b.height.le with r|r
  · have q := turn_loss b p a v
    rcases cost_lower r (by omega) with eq|lt
    · rw [eq,q]
      rcases hi.eq_or_lt with t|t
      · exact Or.inl ⟨t,rfl⟩
      · exact Or.inr (lt_add_of_pos_right _ (mul_pos p2 (by omega)))
    right
    apply lt_of_le_of_lt (b := energy n h N l (v-h) (n-d) (n-d))
    · rw [q]
      exact le_add_of_nonneg_right (mul_nonneg p2.le (by omega))
    · exact add_lt_add_left (mul_lt_mul_of_pos_left lt hn) _
  · right
    have z : (-v-h)^2 ≤ u^2 := by
      nlinarith [mul_nonneg (show 0 ≤ u-(v+h) by omega) (show 0 ≤ u+(v+h) by omega)]
    have q := turn_loss b p a (-v)
    have t : energy n h N l (-v) d d = energy n h N l v d d := by simp [energy]
    rw [t] at q
    apply lt_of_lt_of_le (b := energy n h N l (-v-h) (n-d) (n-d))
    · rw [q]
      exact lt_add_of_pos_right _ (mul_pos p2 (by omega))
    exact add_le_add_left (mul_le_mul_of_nonneg_left z hn.le) _

end
end EPI.Elliptic
