import EPI.EndpointPolynomial

/-! A finite alternative to the two geometric tests. One empty system and
one independent system suffice by the ranks of the intervening leading rows. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

open EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {f g : R K} {i : Fin 2} {s u : ℕ}

variable (F : ℕ → Submodule K (R K)) [∀ n, Module.Finite K (F n)]

namespace Filtered
variable {F} (h : Filtered F)
include h

theorem step (s : ℕ) :
    finrank K (F s) ≤ finrank K (F (s+1)) ∧
      finrank K (F (s+1)) ≤ finrank K (F s) + (s+1) := by
  let _ := forms_finite K s
  have e : layer F s ≤ forms K s := by
    rintro _ ⟨f,_,rfl⟩
    exact homogeneousComponent_mem ..
  have g := Submodule.finrank_mono e
  rw [forms_rank] at g
  rw [← h.graded,Nat.add_comm]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left g _⟩

theorem lower_mono : Monotone fun s => finrank K (F s) :=
  monotone_nat_of_le_succ fun s => (h.step s).1

theorem upper_mono {s v L : ℕ} (a : v ≤ s) (b : finrank K (F v) + L ≤ tri v) :
    finrank K (F s) + L ≤ tri s := by
  induction s, a using Nat.le_induction with
  | base => exact b
  | succ s _ ih =>
    have l := (h.step s).2
    rw [tri_step]
    omega

end Filtered

end
end EPI.Endpoint
