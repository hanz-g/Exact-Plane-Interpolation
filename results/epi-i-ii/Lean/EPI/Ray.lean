import EPI.SexticBounds

/-! Exact counts on the highlighted ray of Part I, and the split
between the adjoint and the two exceptional positive multiples. -/
namespace EPI.Sextic
open BiranII
set_option autoImplicit false

def d₀ : ℤ := 6663
def m₀ : ℤ := 2107

theorem numerical : square d₀ m₀ = 1079 ∧ κ d₀ m₀ = 1081 ∧ χ d₀ m₀ = 0 ∧
    square (d₀+3) (m₀+1) = -1084 ∧ square (2*d₀+3) (2*m₀+1) = -9 := by
  decide

theorem previous : nextD 174 55 = d₀ ∧ nextM 174 55 = m₀ ∧ Orbit d₀ m₀ :=
  ⟨by decide,by decide,Orbit.one.step.step⟩

theorem count (k : ℤ) :
    2 * χ (k*d₀) (k*m₀) = (k-1)*(1079*k-2) := by
  rw [position]
  unfold d₀ m₀ square κ
  ring

theorem count_nat (k : ℕ) (hk : 1 ≤ k) :
    tri (k*6663+1) - 10*tri (k*2107) = (k-1)*(1079*k-2)/2 := by
  have a := χ_nat (k*6663) (k*2107)
  push_cast at a
  have e := count k
  unfold d₀ m₀ at e
  rw [a] at e
  have he : (0 : ℤ) ≤ (k-1)*(1079*(k : ℤ)-2) :=
    mul_nonneg (by omega) (by omega)
  have eb : ((k-1 : ℕ) : ℤ) * ((1079*k-2 : ℕ) : ℤ) =
      ((k : ℤ)-1)*(1079*(k : ℤ)-2) := by
    rw [Nat.cast_sub hk,Nat.cast_sub (by omega : 2 ≤ 1079*k)]
    norm_num
  rw [← eb,← Nat.cast_mul] at e he
  omega

theorem strip_iff {k : ℤ} (hk : 1 ≤ k) :
    Strip (k*d₀) (k*m₀) ↔ k = 1 ∨ k = 2 := by
  constructor
  · intro h
    have a := h.2.2.2
    unfold d₀ m₀ at a
    by_contra! hl
    have b : 3 ≤ k := by omega
    nlinarith [mul_nonneg (show 0 ≤ k-3 by omega) (show 0 ≤ 1079*k+1075 by omega)]
  · rintro (rfl|rfl) <;> unfold Strip d₀ m₀ <;> decide

theorem adjoint_positive {k : ℤ} (hk : 3 ≤ k) : 0 < square (k*d₀+3) (k*m₀+1) := by
  unfold square d₀ m₀
  nlinarith [mul_nonneg (show 0 ≤ k-3 by omega) (show 0 ≤ 1079*k+1075 by omega)]

theorem double_parameters :
    r (2*d₀) (2*m₀) = 354 ∧ x (2*d₀) (2*m₀) = 110 ∧
    h (2*d₀) (2*m₀) = 118 ∧ p (2*d₀) (2*m₀) = 21 ∧
    u (2*d₀) (2*m₀) = 8 ∧ remainder (2*d₀) (2*m₀) = 0 ∧ χ (2*d₀) (2*m₀) = 1078 := by
  decide

theorem ray_size : tri 6664 = 22207780 ∧ 10*tri 2107 = 22207780 := by
  have a := tri_double 6664
  have b := tri_double 2107
  omega

theorem ray_small (k : ℤ) :
    2 * χ (k*19) (k*6) = (k-1)*(k-2) := by
  rw [position]
  unfold square κ
  ring

end EPI.Sextic
