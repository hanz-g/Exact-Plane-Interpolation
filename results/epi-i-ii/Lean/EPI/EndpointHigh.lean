import EPI.EndpointLow

/-! The first nonspecial term bounds the increasing branch. For a shifted
squared norm τ, the integer τ−u(u+1) bounds its square root when (u+1)² ≤ τ. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

variable {H : ℕ → ℕ} {s k L σ t p : ℕ}

theorem root_bound {u τ : ℕ} (h : (u+1)^2 ≤ τ) :
    ∃ r, τ ≤ r^2 ∧ u*(u+1)+r = τ := by
  refine ⟨τ-u*(u+1),?_,?_⟩
  · have e : u+1 ≤ τ-u*(u+1) := by
      apply Nat.le_sub_of_add_le
      nlinarith
    have v : u*(u+1) + (τ-u*(u+1)) = τ :=
      Nat.add_sub_of_le (by nlinarith)
    let x := τ-u*(u+1)
    change τ ≤ x^2
    change u*(u+1) + x = τ at v
    have m : (u+1) ≤ x := e
    nlinarith [Nat.mul_le_mul (show u+1 ≤ x from m) m]
  · exact Nat.add_sub_of_le (by nlinarith)

namespace Tests
variable (a : Tests H L σ t p) (h : Profile H)
include a h

omit h in
theorem first_regular (v : tri (s+1) < H (s+1) + L)
    (l : H (s+2) + L ≤ tri (s+2))
    (e : 2 * H (s+1) + (s+2) ≤ 2 * H (s+2)) :
    Estimate H L s (σ+2*t+p) (t+p) := by
  have b : (s+3)^2 ≤ σ+2*t+p := le_of_not_gt (fun g => v.not_ge (a.high s g))
  obtain ⟨r,c,w⟩ := root_bound (u:=s+2) b
  refine ⟨r,c,?_⟩
  rw [← tri_double] at w
  have m := a.length
  have t' := tri_step (s+1)
  change tri (s+2) = tri (s+1) + (s+1) + 1 at t'
  omega

end Tests

end
end EPI.Endpoint
