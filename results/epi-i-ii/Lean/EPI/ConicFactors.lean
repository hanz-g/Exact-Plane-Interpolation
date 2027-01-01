import EPI.ConicEdge

/-! Normalize the product of forced factors in every degree and the
squarefree product that enters the extra insertion. -/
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

def thirdA (v : Diagram) (a b : K × K) := if v.core.star then a else b
def thirdB (v : Diagram) (c d : K × K) := if v.core.star then d else c

def pack (v : Diagram) (j : ℕ) {T : Type*} [Monoid T] (X Y Z : T) :=
  X^(v.p-j)*(Y^(v.q-j)*Z^(v.r-j))

def weightAt (v : Diagram) (s : K) (a b c d : K × K) (j : ℕ) :=
  pack v j (width s a b) (width s a c) (width s (thirdA v a b) (thirdB v c d))

def scalarAt (v : Diagram) (s : K) (a b c d : K × K) :=
  width s a b * (width s a c * width s (thirdA v a b) (thirdB v c d))

def common (v : Diagram) (s x y z : K) (j : ℕ) :=
  pack v j (Star.line s x) (Star.line s y) (Star.line s z)

namespace Directions
variable (h : Directions v s x y z a b c d)
include h

theorem edge : Along s z (thirdA v a b) (thirdB v c d) := by
  have t := h.third
  unfold thirdA thirdB
  split <;> simp_all only [Bool.false_eq_true, ↓reduceIte]

theorem weight_ne (j : ℕ) : weightAt v s a b c d j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h.first.nonzero)
    (mul_ne_zero (pow_ne_zero _ h.second.nonzero) (pow_ne_zero _ h.edge.nonzero))

theorem scalar_ne : scalarAt v s a b c d ≠ 0 :=
  mul_ne_zero h.first.nonzero (mul_ne_zero h.second.nonzero h.edge.nonzero)

theorem third_eq : v.edge a b c d =
    C (width s (thirdA v a b) (thirdB v c d)) *
      fixedEdge s z (intercept s z (thirdA v a b)) := by
  rw [← h.edge.eqn]
  unfold Diagram.edge thirdA thirdB
  split <;> rfl

theorem third_top : top 1 (v.edge a b c d) =
    C (width s (thirdA v a b) (thirdB v c d)) * Star.line s z := by
  rw [← h.edge.top]
  unfold Diagram.edge thirdA thirdB
  split <;> rfl

theorem fixed (j : ℕ) : v.G a b c d j = C (weightAt v s a b c d j)*common v s x y z j := by
  rw [Diagram.G,h.first.top,h.second.top,h.third_top]
  simp only [weightAt,common,pack,map_mul,map_pow,mul_pow]
  ring

theorem phi : v.D a b c d = C (scalarAt v s a b c d)*Star.cubic s x y z := by
  rw [Diagram.D,h.first.top,h.second.top,h.third_top]
  simp only [scalarAt,Star.cubic,map_mul]
  ring

end Directions

end
end EPI.Quartet.Conic
