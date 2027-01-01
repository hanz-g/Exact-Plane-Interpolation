import EPI.ConicDrop

/-! The product of active equations restores the preceding affine
divisor. Scalar units from the original edge normalizations cancel. -/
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

open Trace

theorem divisor_ne (j : ℕ) : w.divisor j ≠ 0 := by
  intro z
  have g := w.leading j
  rw [z,map_zero] at g
  exact o.v.G_ne o.general _ g.symm

theorem extra_product (j : ℕ) :
    pinned o.v s w.x w.y w.z w.h (j+1) * extra o.v (j+1) s w.x w.y w.z w.h =
      pinned o.v s w.x w.y w.z w.h j := by
  rw [pinned,pinned,pack,pack,extra,mul_mul_mul_comm,mul_mul_mul_comm
    (fixedEdge s w.y _ ^ _),decrement,decrement,decrement]

theorem recover (j : ℕ)
    (a : checkEdge (j+1) o.v.p s w.x 0 f = 0)
    (b : checkEdge (j+1) o.v.q s w.y 0 f = 0)
    (c : checkEdge (j+1) o.v.r s w.z w.h f = 0) :
    w.divisor j ∣ w.divisor (j+1)*f := by
  obtain ⟨x,y,z⟩ := w.orig.distinct o.general
  obtain ⟨g,rfl⟩ := extra_dvd x y z a b c
  refine ⟨C (w.scale (j+1)/w.scale j)*g,?_⟩
  rw [divisor,divisor,mul_assoc,← mul_assoc (pinned ..),w.extra_product]
  rw [mul_mul_mul_comm (C (w.scale j)),← map_mul,mul_div_cancel₀ _ (w.scale_ne _)]

theorem split_degree (o : Cluster K) (j : ℕ) : o.v.l+j = o.v.fixedDegree j + o.v.rest j := by
  have a := o.v.split_degree j
  unfold Diagram.fixedDegree
  omega

end Model

end
end EPI.Quartet.Conic
