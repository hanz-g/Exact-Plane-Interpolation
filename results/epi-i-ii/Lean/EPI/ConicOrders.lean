import EPI.ConicBounded

/-! On exactly the edges whose fixed multiplicity drops, the residual
orders at the two endpoints add to the whole remaining degree. -/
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

namespace Residual
variable (v : Diagram) (j : ℕ)

def A := v.x-(v.p-j)-(v.q-j)-(if v.core.star then v.r-j else 0)
def B := v.y-(v.p-j)-(if v.core.star then 0 else v.r-j)
def D := v.z-(v.q-j)-(if v.core.star then 0 else v.r-j)
def E := v.t-(if v.core.star then v.r-j else 0)

def U := if v.core.star then A v j else B v j
def V := if v.core.star then E v j else D v j

theorem marks :
    v.residual a b c d j f ↔ Marks a b c d (A v j) (B v j) (D v j) (E v j) f := by
  unfold Diagram.residual A B D E
  split <;> simp

theorem ab (h : j ≤ v.p) : v.rest j = A v j + B v j := by
  have e := v.ab
  unfold Diagram.rest Diagram.fixedDegree A B
  unfold Diagram.x Diagram.y at e ⊢
  cases k : v.core.star <;> simp only [k,Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega

theorem ac (h : j ≤ v.q) : v.rest j = A v j + D v j := by
  have e := v.ac
  unfold Diagram.rest Diagram.fixedDegree A D
  unfold Diagram.x Diagram.z at e ⊢
  cases k : v.core.star <;> simp only [k,Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega

theorem third (h : j ≤ v.r) : v.rest j = U v j + V v j := by
  have e := v.third
  unfold Diagram.rest Diagram.fixedDegree U V A B D E
  unfold Diagram.x Diagram.y Diagram.z Diagram.t at e ⊢
  cases k : v.core.star <;> simp only [k,Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega

theorem third_marks {v : Diagram} {j : ℕ} (h : v.residual a b c d j f) :
    f ∈ markedIdeal (thirdA v a b)^(U v j) ∧
    f ∈ markedIdeal (thirdB v c d)^(V v j) := by
  have h := (marks _ _).mp h
  unfold thirdA thirdB U V
  split
  · exact ⟨h.one,h.four⟩
  · exact ⟨h.two,h.three⟩

end Residual

end
end EPI.Quartet.Conic
