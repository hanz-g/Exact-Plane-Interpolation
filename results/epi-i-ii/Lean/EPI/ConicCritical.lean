import EPI.ConicPower

/-! The full polar expansion on the actual graded critical row,
including both trivializations and the minus sign of lifting. -/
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

open LinearMap EPI.Collision
namespace Model
variable (w : Model o s)

variable [CharZero K]

variable {W : Type*} [AddCommGroup W] [Module K W]
  (F : ∀ j, W →ₗ[K] Layer K j)

theorem critical (h : 4 ≤ o.v.core.h) :
    ∃ v : Fin (count o) → K → Row o.jets o.label.val,
      (∀ i, Family (v i)) ∧
      (∀ i, ∃ u : Kˣ, v i 0 = u • o.row (output h s i)) ∧
      ∀ (x : W) (f : o.H), o.fixed*f.val = form K o.v.l (F o.v.l x) →
        ∃ r : K → Row o.jets o.label.val, Family r ∧
          ∀ᶠ t in cofinite, (w.motion t).drift F x o.label =
            (∑ i : Fin (count o), ((t^(count o-i.val))⁻¹ * firstJet (o:=o) s f i) • v i t) +
              r t := by
  obtain ⟨y,hy,b,l⟩ := w.polar
  refine ⟨fun i t => take o (y i t),fun i => (hy i).map (take o),
    fun i => w.coefficient h i (b i),fun x f u => ?_⟩
  obtain ⟨r,a,g⟩ := l f
  refine ⟨_,(a.map (residue o (o.v.l-1))).neg,?_⟩
  filter_upwards [g] with t ht
  obtain ⟨p,hp,m,k⟩ := ht
  rw [w.critical_value F x hp (m.trans u),k,map_add,neg_add]
  have z (t : K) : take o (termsAt (count o) y (firstJet (o:=o) s f) t) =
      ∑ i : Fin (count o), ((t^(count o-i.val))⁻¹ * firstJet (o:=o) s f i) •
        take o (y i t) := by simp only [termsAt,map_sum,map_smul]
  exact congrArg (· + -residue o (o.v.l-1) (r t)) (z t)

end Model

end
end EPI.Quartet.Conic
