import BiranIIAdjacent
import Mathlib.Tactic.Linarith

/-! Part II §6. Plane Hilbert functions with their strict cutoff: H (s+1)
counts sections in degree s. Express convexity by addition on natural numbers. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

structure Profile (H : ℕ → ℕ) : Prop where
  empty : H 0 = 0
  growth : ∀ s, H s < H (s+1) → 2 * H (s+1) + 1 ≤ H s + H (s+2)

variable {H : ℕ → ℕ} {s k L σ t p : ℕ}

namespace Profile

theorem increases (h : Profile H) (s : ℕ) (a : 0 < H (s+1)) :
    H s < H (s+1) := by
  induction s with
  | zero => rwa [h.empty]
  | succ s ih =>
    by_cases z : H (s+1) = 0
    · rwa [z]
    have b := ih (Nat.pos_of_ne_zero z)
    change H (s+1) < H (s+2)
    have l := h.growth s b
    omega

theorem convex (h : Profile H) (s : ℕ) (a : 0 < H (s+1)) :
    2 * H (s+1) + 1 ≤ H s + H (s+2) :=
  h.growth s (h.increases _ a)

theorem forward (h : Profile H) (s : ℕ) (a : 0 < H (s+1))
    (e : 2 * H s + (s+1) ≤ 2 * H (s+1)) :
    0 < H (s+2) ∧ 2 * H (s+1) + (s+2) ≤ 2 * H (s+2) := by
  have u := h.convex _ a
  omega

theorem backward (h : Profile H) (s : ℕ) (a : 0 < H (s+1))
    (e : 2 * H (s+2) ≤ 2 * H (s+1) + (s+2)) :
    2 * H (s+1) ≤ 2 * H s + (s+1) := by
  have u := h.convex _ a
  omega

end Profile

end
end EPI.Endpoint
