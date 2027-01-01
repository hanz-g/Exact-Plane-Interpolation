import EPI.ConicTests
import EPI.ConicAssociate

/-! Peeling the affine divisor from a moving lift, including the zero lift. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

variable {x y z : K}

variable {s : K} {j : ℕ}

variable {v : Diagram}

variable {o : Cluster K} {e : ℕ}

namespace Model
variable (w : Model o s)

theorem peel (j : ℕ) :
    ∀ᶠ t in cofinite, ∀ f : R K, f ∈ system o.v.w (w.motion t).points (o.v.l+j) →
      ∃ g : R K, f = w.divisor j * g ∧ g.totalDegree ≤ o.v.rest j ∧
        o.v.residual (w.seed.a t) (w.seed.b t) (w.seed.c t) (w.seed.d t) j g := by
  filter_upwards [w.points,w.regular,w.association j] with t e h a
  intro f hf
  by_cases z : f = 0
  · refine ⟨0,by rw [z,mul_zero],by simp,?_⟩
    rw [Residual.marks, marks_iff]
    exact fun _ => zero_mem _
  rw [e,mem_system] at hf
  obtain ⟨u,_,hu⟩ := a
  obtain ⟨g,r,b,m⟩ := o.v.divide h j (marks_iff.mpr hf.2) z hf.1
  refine ⟨C u*g,?_,?_,?_⟩
  · rw [← affine_prod o.v _ _ _ _ j,hu] at r
    rw [r,mul_comm (C u),mul_assoc]
  · rw [← smul_eq_C_mul]
    exact (totalDegree_smul_le ..).trans b
  · rw [Residual.marks,marks_iff] at m ⊢
    exact fun i => Ideal.mul_mem_left _ _ (m i)

theorem head_term (j : ℕ) {P : R K} (h : P ∈ o.allowed (o.v.l+j)) :
    ∃ H : R K, ∀ g : R K, g.totalDegree ≤ o.v.rest j →
      top (o.v.l+j) (w.divisor j * g) = P → top (o.v.rest j) g = H := by
  rw [Cluster.allowed,Diagram.target_add,Diagram.part,mem_multiple] at h
  obtain ⟨H,_,rfl⟩ := h
  refine ⟨H,fun g b e => ?_⟩
  rw [split_degree o j,top_mul (w.bound _) b,w.leading] at e
  exact mul_left_cancel₀ (o.v.G_ne o.general j) e

theorem moving_lift (k : ℕ) {P : R K} (h : P ∈ o.allowed k) (r : Cluster.Motion o) :
    ∃ f : R K, f ∈ system o.v.w r.points k ∧ top k f = P := by
  rw [← r.fixed, ← o.v.local_symbol r.general, symbol, filtered_step] at h
  exact h

end Model

end
end EPI.Quartet.Conic
