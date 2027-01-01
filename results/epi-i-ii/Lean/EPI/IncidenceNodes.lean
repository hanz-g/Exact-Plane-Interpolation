import EPI.IncidenceBaseFree

/-! Transversality on both parameter charts, distinct node images, and the six simple intersections with the marked line. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

variable {K : Type*} [Field K] {x : Point K}

def determinant (a b c : Fin 3 → K) :=
  (Matrix.of (![a,b,c] : Fin 3 → Fin 3 → K)).det

theorem rows (a b c d e f g h i : K) :
    determinant ![a,b,c] ![d,e,f] ![g,h,i] =
      a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g) := by
  simp [determinant,Matrix.det_fin_three]
  ring

theorem line_simple (h : Open x) (i : Fin 4) :
    dTriple x (root x i) 1 1 0 1 ≠ 0 := by
  change dTriple x (Term.atPoint x (anchor i)) 1 1 0 1 ≠ 0
  rw [tangent_at]
  exact h.simple i

theorem first_transverse (h : Open x) :
    determinant (triple x 1 0) (dTriple x 0 1 1 0) (dTriple x 1 0 0 1) ≠ 0 := by
  rw [(endpoints x).2,(tangent_at_endpoints x).1,(tangent_at_endpoints x).2,rows]
  have n : x 4 ≠ 0 := h.top
  simpa using n

theorem transverse (h : Open x) (i : Fin 9) :
    let s := Term.atPoint x (left i)
    let t := Term.atPoint x (right i)
    determinant (onLine x s) (dTriple x s 1 1 0) (dTriple x t 1 1 0) ≠ 0 := by
  dsimp only
  rw [evaluate,tangent_at,tangent_at,rows]
  exact h.transverse i

theorem same_node (h : Open x) (v : value system x = 0) (i : Fin 9) :
    let a := onLine x (Term.atPoint x (left i))
    let b := onLine x (Term.atPoint x (right i))
    a 1 ≠ 0 ∧ b 1 ≠ 0 ∧ b 1 • a = a 1 • b := by
  dsimp only
  rw [evaluate,evaluate]
  refine ⟨(h.chart i).1,(h.chart i).2,?_⟩
  obtain ⟨s,t⟩ := cross_eq v i
  funext j
  fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul]
  · exact (mul_comm _ _).trans ((sub_eq_zero.mp s).trans (mul_comm _ _))
  · exact mul_comm _ _
  exact (mul_comm _ _).trans ((sub_eq_zero.mp t).trans (mul_comm _ _))

theorem distinct_nodes (h : Open x) :
    Function.Injective (fun i => AffineNode x (node i).1) := by
  intro i j e
  by_contra u
  have a := congrArg Prod.fst e
  exact h.separate i j u (sub_eq_zero.mpr ((div_eq_div_iff (h.chart i).1 (h.chart j).1).mp a))

theorem distinct_anchors (h : Open x) :
    Function.Injective (fun i => Term.atPoint x (X (anchor i)) / Term.atPoint x (Z (anchor i))) := by
  intro i j e
  by_contra u
  exact h.residual i j u (sub_eq_zero.mpr ((div_eq_div_iff (h.line i) (h.line j)).mp e))

theorem simple_endpoints [CharZero K] (h : Open x) :
    dTriple x 0 1 1 0 1 ≠ 0 ∧ dTriple x 1 0 0 1 1 ≠ 0 := by
  rw [(tangent_at_endpoints x).1,(tangent_at_endpoints x).2]
  exact ⟨show (16 : K) ≠ 0 by norm_num,h.top⟩

end Marked

end
end EPI.Incidence
