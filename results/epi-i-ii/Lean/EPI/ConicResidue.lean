import EPI.ConicDecrement
import EPI.ConicDrift

/-! Rows of degree at least the initial degree only depend on the top
component and the restrictions to edges whose multiplicity drops. -/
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

open EPI.Collision LinearMap Trace

theorem vanish_row (j : ℕ) (b : g.totalDegree ≤ o.v.l+j)
    (a : w.divisor j ∣ g) : residue o (o.v.l+j) g = 0 := by
  obtain ⟨f,rfl⟩ := a
  by_cases z : f = 0
  · rw [z,mul_zero,map_zero]
  rw [totalDegree_mul_of_isDomain (w.divisor_ne _) z,w.exact_degree,split_degree o j] at b
  have h := Nat.le_of_add_le_add_left b
  rw [residue,comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  apply (kernel_form o.v.w (sites o.a o.b o.c o.d) _).mpr
  rw [← layerCoeff_top,form_of_coeff (homogeneousComponent_mem ..),
    o.v.local_symbol o.general, Diagram.target_add, Diagram.part, Diagram.tailSpace,
    ite_eq_right (by simp [w.odd]),mem_multiple]
  refine ⟨_,homogeneousComponent_mem (o.v.rest j) f,?_⟩
  rw [split_degree o j,top_mul (w.bound j) h,w.leading]

theorem killed (j : ℕ) (b : f.totalDegree ≤ o.v.rest (j+1))
    (hf : top (o.v.rest (j+1)) f = 0)
    (u : checkEdge (j+1) o.v.p s w.x 0 f = 0)
    (v : checkEdge (j+1) o.v.q s w.y 0 f = 0)
    (r : checkEdge (j+1) o.v.r s w.z w.h f = 0) :
    residue o (o.v.l+j) (w.divisor (j+1)*f) = 0 := by
  apply w.vanish_row j _ (w.recover j u v r)
  rcases (vanish b).mp hf with z|z
  · simp [z]
  apply (totalDegree_mul ..).trans
  have a := split_degree o (j+1)
  rw [w.exact_degree]
  omega

end Model

end
end EPI.Quartet.Conic
