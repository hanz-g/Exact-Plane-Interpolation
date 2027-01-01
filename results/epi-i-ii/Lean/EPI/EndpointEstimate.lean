import EPI.EndpointHigh

/-! Integral form of both bounds in the plane endpoint lemma. There is no
rounding loss. The witness r can be replaced by the exact square root. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

variable {H : ℕ → ℕ} {s k L σ t p : ℕ}

namespace Tests
variable (a : Tests H L σ t p) (h : Profile H)
include a h

theorem ascending (k s : ℕ) (x : Special H L s)
    (e : 2 * H s + (s+1) ≤ 2 * H (s+1))
    (g : H (s+k+1) + L ≤ tri (s+k+1)) :
    Estimate H L s (σ+2*t+p) (t+p) := by
  induction k generalizing s with
  | zero => exact (x.2.not_ge g).elim
  | succ k ih =>
    obtain ⟨y,w⟩ := h.forward s x.1 e
    by_cases b : H (s+2) + L ≤ tri (s+2)
    · exact a.first_regular x.2 b w
    rw [show s+(k+1)+1 = (s+1)+k+1 by omega] at g
    obtain ⟨r,c,v⟩ := ih (s+1) ⟨y,lt_of_not_ge b⟩ w g
    refine ⟨r,c,?_⟩
    change 4 * H (s+2) + 2 * L + r ≤ 2 * tri (s+1+1) + (t+p) at v
    rw [tri_step (s+1)] at v
    omega

theorem either_bound (x : Special H L s) :
    Estimate H L s σ t ∨ Estimate H L s (σ+2*t+p) (t+p) := by
  rcases le_total (2 * H (s+1)) (2 * H s + (s+1)) with l|l
  · exact Or.inl (a.descending h s x.1 l)
  · right
    apply a.ascending h (σ+2*t+p) s x l
    apply a.high
    nlinarith

theorem bound (x : Special H L s) : Estimate H L s σ (t+p) := by
  rcases a.either_bound h x with ⟨r,c,v⟩|⟨r,c,v⟩
  · exact ⟨r,c,by omega⟩
  · exact ⟨r,by omega,v⟩

end Tests

end
end EPI.Endpoint
