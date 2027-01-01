import EPI.EndpointPropagation

/-! Only two actual cutoff dimensions per list need checking. The integer
conditions allow the floor, the ceiling and the integral boundary cases. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

structure FiniteTests (H : ℕ → ℕ) (L σ t p : ℕ) : Prop where
  empty : ∃ u, σ ≤ u^2 ∧ H u = 0
  independent : ∃ v, (v = 0 ∨ (v+1)^2 ≤ σ + 2*t + p) ∧ H v + L ≤ tri v

open EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {f g : R K} {i : Fin 2} {s u : ℕ}

open EPI.Quartet EPI.Quartet.Cluster
variable {I J : Type*} [CharZero K] (u : J ⊕ I → K × K) (n : J → ℕ)
  (q : I → Cluster K) (w : I → Orders)

theorem from_finite {L σ t p : ℕ} (e : 2 * L = σ + t)
    (a : FiniteTests (dimensions u n q w) L σ t p) :
    Tests (dimensions u n q w) L σ t p := by
  have h := series_filtered u n q w
  refine ⟨e,?_,?_⟩
  · obtain ⟨v,b,c⟩ := a.empty
    intro d l
    have z : v ≤ d := by
      by_contra! j
      have y : dimensions u n q w (d+1) ≤ dimensions u n q w v := h.lower_mono j
      exact l.not_ge (y.trans_eq c)
    exact b.trans (Nat.pow_le_pow_left z 2)
  · obtain ⟨v,b,c⟩ := a.independent
    intro d l
    apply h.upper_mono _ c
    rcases b with rfl|b
    · omega
    by_contra! g
    exact l.not_ge ((Nat.pow_le_pow_left (show d+3 ≤ v+1 by omega) 2).trans b)

end
end EPI.Endpoint
