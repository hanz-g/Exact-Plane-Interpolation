import EPI.EndpointEstimate
import EPI.LeadingLayer

/-! Multiplication by both variables strictly enlarges any nonzero finite
space of binary forms. Equality would force divisibility by every power of X₀. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

open EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {f g : R K} {i : Fin 2} {s u : ℕ}

theorem transverse_variables (K : Type*) [Field K] :
    ¬ (X (0:Fin 2) : R K) ∣ X 1 := by
  intro h
  have z := map_dvd (eval (fun i : Fin 2 => if i = 0 then (0:K) else 1)) h
  simp at z

theorem arbitrary_power (W : Submodule K (R K))
    (e : multiple (X 1) W ≤ multiple (X 0) W) (s : ℕ) :
    ∀ f ∈ W, X 0 ^ s ∣ f := by
  induction s with
  | zero => simp
  | succ s ih =>
    intro f h
    obtain ⟨g,v,t⟩ := (mem_multiple ..).mp (e ((mem_multiple ..).mpr ⟨f,h,rfl⟩))
    obtain ⟨y,rfl⟩ := ih g v
    apply prime_X.pow_dvd_of_dvd_mul_left _ (transverse_variables K)
    exact ⟨y,by rw [← t,pow_succ',mul_assoc]⟩

theorem strict_binary {W Z : Submodule K (R K)} [Module.Finite K W] [Module.Finite K Z]
    (a : multiple (X 0) W ≤ Z) (b : multiple (X 1) W ≤ Z) (h : 0 < finrank K W) :
    finrank K W + 1 ≤ finrank K Z := by
  by_contra! v
  have e : multiple (X 0) W = Z := by
    apply Submodule.eq_of_le_of_finrank_le a
    rw [multiple_rank (X_ne_zero _)]
    omega
  have j : multiple (X 1) W ≤ multiple (X 0) W := b.trans_eq e.symm
  rw [finrank_pos_iff,Submodule.nontrivial_iff_ne_bot,Submodule.ne_bot_iff] at h
  obtain ⟨f,hf,z⟩ := h
  obtain ⟨g,t⟩ := arbitrary_power W j (f.totalDegree+1) f hf
  have r := congrArg totalDegree t
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _))
    (right_ne_zero_of_mul (fun a => z (t.trans a))),totalDegree_X_pow] at r
  omega

end
end EPI.Endpoint
