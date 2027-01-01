import EPI.ConicDivide

/-! Uniform regularity above the exceptional row, and identically zero
drift below it, independent of the lift chosen for the fixed symbol. -/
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

open EPI.Collision LinearMap
variable {W : Type*} [AddCommGroup W] [Module K W]
  (F : ∀ j, W →ₗ[K] Layer K j)

theorem stable (k : ℕ) (hk : o.v.l ≤ k) {P : R K} (p : P ∈ o.allowed (k+1)) :
    ∃ u : K → Row o.jets k, Family u ∧ ∀ᶠ t in cofinite, ∀ f : R K,
      f ∈ system o.v.w (w.motion t).points (k+1) →
      top (k+1) f = P → residue o k f = u t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨H,h⟩ := w.head_term (j+1) p
  obtain ⟨y,e,r⟩ := w.tested (j+1) H
  obtain ⟨D,d⟩ := w.factor j
  refine ⟨_,e.map D,?_⟩
  filter_upwards [r,w.peel (j+1)] with t a b
  intro f hf hp
  obtain ⟨g,rfl,bg,c⟩ := b f hf
  rw [← a g bg (h g bg hp) c]
  exact (d g bg).symm

theorem off (x : W) (l : ∀ k, form K k (F k x) ∈ o.allowed k)
    (j : Fin o.v.cutoff) (hj : j ≠ o.label) :
    ∃ u : K → Row o.jets j.val, Family u ∧
      ∀ᶠ t in cofinite, (w.motion t).drift F x j = u t := by
  by_cases k : o.v.l ≤ j.val
  · obtain ⟨u,e,r⟩ := w.stable _ k (l _)
    refine ⟨_,e.neg,?_⟩
    filter_upwards [r] with t a
    obtain ⟨f,hf,h⟩ := moving_lift _ (l (j.val+1)) (w.motion t)
    rw [drift_value F _ x j hf h,a f hf h]
  · have b : j.val+1 < o.v.l := by
      have c : j.val ≠ o.v.l-1 := fun h => hj (Fin.ext h)
      omega
    have z := l (j.val+1)
    rw [Cluster.allowed,Diagram.target,ite_eq_left b,Submodule.mem_bot] at z
    exact ⟨_,Family.fixed 0,Eventually.of_forall fun t => drift_zero F _ x j z⟩

end Model

end
end EPI.Quartet.Conic
