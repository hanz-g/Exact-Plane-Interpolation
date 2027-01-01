import EPI.QuartetDirections

/-! Part II §9 through the independent leading vectors. Either side may
have rank zero, and any additional cofinite direction tests can be imposed. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPI.Leading EPI.Collision EPI.Matching LinearMap Filter
namespace Cluster
variable {V U I : Type*} [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  (C : V →ₗ[K] U) (q : I → Cluster K) (F : I → ∀ j, V →ₗ[K] Layer K j)
  [DecidableEq I]

variable [Fintype I] [CharZero K] [FiniteDimensional K V] [FiniteDimensional K U]

def Matched (x : Odd q → ℕ) (p : Odd q → K) : Prop :=
  ∃ l : x ≤ capacity q,
    LinearIndependent K (series (inputCoeff C q F) (l.trans (cap_in q)) p) ∧
    LinearIndependent K (series (outputCoeff C q F) (l.trans (cap_out q)) p)

theorem match_given {x : Odd q → ℕ} (h : Counts C q F x)
    {G : Odd q → K → Prop} (g : ∀ i, ∀ᶠ t in cofinite, G i t) :
    ∃ p : Odd q → K, (∀ i, G i (p i)) ∧ Matched C q F x p := by
  have l := h.1
  have u : Matching.Fits (fun i => vectors K (inputCoeff C q F i)) x := by
    rw [funext (input_vectors C q F)]
    exact fun X => (h.2.2.1 X).trans_eq (rank_P C q F X).symm
  have v : Matching.Fits (fun i => vectors K (outputCoeff C q F i)) x := by
    rw [funext (output_vectors C q F)]
    exact fun Y => (h.2.2.2 Y).trans_eq (rank_Q C q F Y).symm
  obtain ⟨p,hp,r,s⟩ := realize (inputCoeff C q F) (outputCoeff C q F)
    (l.trans (cap_in q)) (l.trans (cap_out q)) u v g
  exact ⟨p,hp,l,r,s⟩

theorem odd_directions (h : OddTest C q F) {G : Odd q → K → Prop}
    (g : ∀ i, ∀ᶠ t in cofinite, G i t) :
    ∃ (x : Odd q → ℕ) (p : Odd q → K), Counts C q F x ∧
      Fintype.card (Slots x) = min (k C q F) (z C q F) ∧
        (∀ i, G i (p i)) ∧ Matched C q F x p := by
  obtain ⟨x,hx⟩ := (odd_counts C q F).mp h
  obtain ⟨p,a,b⟩ := match_given C q F hx g
  refine ⟨x,p,hx,?_,a,b⟩
  simpa [Slots,Fintype.card_sigma] using hx.2.1

end Cluster

end
end EPI.Quartet
