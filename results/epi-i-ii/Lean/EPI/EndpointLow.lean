import EPI.EndpointShape

/-! The lower endpoint uses only the emptiness consequence of nefness.
The last zero itself bounds the square root from above. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

/-- The two numerical consequences required from the marked surface.
Here σ is the squared norm, t is the total order, and p counts retained marks. -/
structure Tests (H : ℕ → ℕ) (L σ t p : ℕ) : Prop where
  length : 2 * L = σ + t
  low : ∀ d, 0 < H (d+1) → σ ≤ d^2
  high : ∀ d, σ + 2*t + p < (d+3)^2 → H (d+1) + L ≤ tri (d+1)

def Special (H : ℕ → ℕ) (L d : ℕ) := 0 < H (d+1) ∧ tri (d+1) < H (d+1) + L

def Estimate (H : ℕ → ℕ) (L d σ u : ℕ) : Prop :=
  ∃ r : ℕ, σ ≤ r^2 ∧ 4 * H (d+1) + 2 * L + r ≤ 2 * tri (d+1) + u


variable {H : ℕ → ℕ} {s k L σ t p : ℕ}

namespace Tests
variable (a : Tests H L σ t p) (h : Profile H)
include a h

omit h in
theorem last_zero (z : H s = 0) (u : 0 < H (s+1))
    (l : 2 * H (s+1) ≤ 2 * H s + (s+1)) :
    Estimate H L s σ t := by
  have y := a.low _ u
  refine ⟨s,y,?_⟩
  have b : σ + s ≤ 2 * tri s := by
    rw [tri_double]
    nlinarith
  have e := a.length
  rw [tri_step]
  omega

theorem descending (s : ℕ) (u : 0 < H (s+1))
    (l : 2 * H (s+1) ≤ 2 * H s + (s+1)) :
    Estimate H L s σ t := by
  induction s with
  | zero => exact a.last_zero h.empty u l
  | succ s ih =>
    by_cases z : H (s+1) = 0
    · exact a.last_zero z u l
    have w := Nat.pos_of_ne_zero z
    obtain ⟨r,y,t'⟩ := ih w (h.backward s w l)
    refine ⟨r,y,?_⟩
    rw [tri_step (s+1)]
    omega

end Tests

end
end EPI.Endpoint
