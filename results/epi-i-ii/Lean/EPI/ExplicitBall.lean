import EPI.ExplicitDistance

/-! Quantitative hypotheses and the bound for every modified and shifted nef test. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
namespace Explicit

variable {K I J : Type*} [Field K] [Fintype J] [Fintype I]
  (n : J → ℕ) (q : I → Cluster K) {r : ℝ}

variable [CharZero K] (u : J ⊕ I → K × K) (f : I → Cluster K)

def NefBall (z : Input J I) (ρ : ℝ) : Prop :=
  ∀ y ∈ slice (Labels J I), BiranII.radius (z-y) < ρ → Intersections u f y

def limit (J I : Type*) [Fintype J] [Fintype I] (ε β ρ : ℝ) : ℝ :=
  max (max (2/ε) ((Fintype.card (Labels J I) + 4*(Fintype.card I:ℝ))/β))
    (6*Real.sqrt (Fintype.card (Labels J I))/ρ)

structure Parameters (z : Input J I) (ε β ρ : ℝ) : Prop where
  weights : ∀ i, ε ≤ excess z i
  margin : β ≤ 1 - cost z
  small : ρ ≤ 1
  positive : 0 < ε ∧ 0 < β ∧ 0 < ρ
  nef : NefBall u f z ρ

theorem allowance_eq (J I : Type*) [Fintype J] [Fintype I] :
    (allowance J I:ℝ) = Fintype.card (Labels J I) + 4*(Fintype.card I:ℝ) := by
  simp [allowance,count,retain,Labels]
  ring

variable {ε β ρ : ℝ}

theorem split_bound (r : ℝ) (a : 0 < ε) (b : 0 < β)
    (h : limit J I ε β ρ < r) :
    0 < r ∧ 2/r < ε ∧ allowance J I/r < β ∧ 6*Real.sqrt (Fintype.card (Labels J I))/ρ < r := by
  rw [limit,max_lt_iff,max_lt_iff,← allowance_eq,div_lt_iff₀ a,div_lt_iff₀ b] at h
  have p : 0 < r := pos_of_mul_pos_left (by linarith [h.1.1] : 0 < r*ε) a.le
  exact ⟨p,(div_lt_iff₀ p).mpr (by linarith [h.1.1]),
    (div_lt_iff₀ p).mpr (by linarith [h.1.2]),h.2⟩

theorem perturbed_test (e : agrees u f q) (p : 0 < r)
    (b : 0 < ρ) (t : ρ ≤ 1) (a : 6*Real.sqrt (Fintype.card (Labels J I))/ρ < r)
    (s : countSq (directionAt n q r) = 1) (h : NefBall u f (directionAt n q r) ρ)
    (m : J → ℕ) (w : I → Orders)
    (c : close (vector n (plain q)) (vector m w) 2) : PlaneNef m q w (retain I) u := by
  have h' (i : Labels J I) : |ray r (vector m w) i - directionAt n q r i| ≤ 3/r := by
    have y := abs_sub_le (ray r (vector m w) i) (ray r (vector n (plain q)) i)
      (directionAt n q r i)
    have d := y.trans (add_le_add (close_error c p _) (transform_error _ _ p _))
    rw [← add_div] at d
    norm_num at d
    exact d
  obtain ⟨j,k⟩ := nearby (vector m w) p b t a _ s h'
  exact plane _ _ _ e _ _ j (h _ j k)

end Explicit

end
end EPI.Quartet.Asymptotic
