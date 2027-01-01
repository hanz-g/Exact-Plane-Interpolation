import EPI.ConicRows

/-! The complete graded drift of one moving quadruple in the actual
row quotients, with singular coefficients supported at its critical row. -/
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

variable [CharZero K]

theorem expansion (h : 4 ≤ o.v.core.h) :
    ∃ v : Fin (count o) → K → Rows o.jets o.v.cutoff,
      (∀ i, Family (v i)) ∧
      (∀ i, ∃ u : Kˣ, v i 0 = u • o.placed (output h s i)) ∧
      ∀ (x : W) (f : o.H), (∀ k, form K k (F k x) ∈ o.allowed k) →
        o.fixed*f.val = form K o.v.l (F o.v.l x) →
        ∃ r : K → Rows o.jets o.v.cutoff, Family r ∧
          ∀ᶠ t in cofinite, (w.motion t).drift F x =
            (∑ i : Fin (count o), ((t^(count o-i.val))⁻¹ * firstJet (o:=o) s f i) • v i t) +
              r t := by
  obtain ⟨v,hv,ev,z⟩ := w.critical F h
  refine ⟨fun i t => atLabel o (v i t),fun i => (hv i).map _,?_,?_⟩
  · intro i
    obtain ⟨u,hu⟩ := ev i
    refine ⟨u,?_⟩
    change atLabel o (v i 0) = u • (atLabel o) (o.row (output h s i))
    rw [hu,Units.smul_def,map_smul]
    rfl
  · intro x f l e
    obtain ⟨u,hu,b⟩ := z x f e
    obtain ⟨r,hr,br⟩ := w.fill F x l _ u hu b
    refine ⟨r,hr,?_⟩
    simpa only [map_sum,map_smul] using br

end Model

end
end EPI.Quartet.Conic
