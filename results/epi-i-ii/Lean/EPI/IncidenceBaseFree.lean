import EPI.IncidenceForms
import Mathlib.Tactic.ComputeDegree

/-! The residual quartic splits with its four specified roots. Thus the displayed sextics have no common projective zero, independently of the genus formula. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

namespace Marked

variable {K : Type*} [Field K] {x : Point K}

def root (x : Point K) (i : Fin 4) := contact x (i.castAdd 18)

def quartic (x : Point K) : Polynomial K :=
  Polynomial.C 16 + Polynomial.C (8*x 7)*Polynomial.X +
  Polynomial.C (4*x 6)*Polynomial.X^2 + Polynomial.C (2*x 5)*Polynomial.X^3 +
  Polynomial.C (x 4)*Polynomial.X^4

theorem quartic_degree (x : Point K) : (quartic x).natDegree ≤ 4 := by
  unfold quartic
  compute_degree!

theorem factor_line (x : Point K) (u : K) :
    binaryY x u 1 = u * (quartic x).eval u := by
  simp [binaryY,quartic]
  ring

theorem anchor_eq (s : value system x = 0) (i : Fin 4) :
    binaryY x (root x i) 1 = 0 :=
  (congrFun (evaluate x (anchor i)) 1).trans (line_eq s i)

theorem anchor_ne (h : Open x) (i : Fin 4) :
    binaryZ x (root x i) 1 ≠ 0 := by
  have e : binaryZ x (root x i) 1 = Term.atPoint x (Z (anchor i)) :=
    congrFun (evaluate x (anchor i)) 2
  rw [e]
  exact h.line i

variable [CharZero K]

theorem quartic_split (h : Open x) (s : value system x = 0) :
    (quartic x).roots = Finset.univ.val.map (root x) := by
  classical
  have r : Function.Injective (root x) := h.distinct.comp (Fin.castAdd_injective 4 18)
  let S := Finset.map (⟨root x,r⟩ : Fin 4 ↪ K) univ
  have a : S.card = 4 := by rw [card_map,card_univ,Fintype.card_fin]
  have t : (quartic x).roots = S.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z u
      obtain ⟨i,_,rfl⟩ := mem_map.mp u
      have f := anchor_eq s i
      rw [factor_line] at f
      exact (mul_eq_zero.mp f).resolve_left (h.nonzero _)
    · exact (quartic_degree x).trans a.ge
    intro e
    have f := congrArg (Polynomial.eval 0) e
    norm_num [quartic] at f
  exact t

theorem roots_line (h : Open x) (s : value system x = 0) (z : K) :
    binaryY x z 1 = 0 ↔ z = 0 ∨ ∃ i, root x i = z := by
  have n : quartic x ≠ 0 := by
    intro e
    have f := congrArg (Polynomial.eval 0) e
    norm_num [quartic] at f
  rw [factor_line,mul_eq_zero,← Polynomial.IsRoot.def,← Polynomial.mem_roots n,
    quartic_split h s,Multiset.mem_map]
  simp

theorem affine_free (h : Open x) (s : value system x = 0) (z : K) :
    onLine x z ≠ 0 := by
  intro a
  have b : binaryY x z 1 = 0 := congrFun a 1
  rcases (roots_line h s z).mp b with rfl|⟨i,rfl⟩
  · have c := congrFun a 0
    rw [onLine,(endpoints x).1] at c
    exact h.base c
  exact anchor_ne h i (congrFun a 2)

theorem base_free (h : Open x) (s : value system x = 0) {a b : K}
    (p : a ≠ 0 ∨ b ≠ 0) : triple x a b ≠ 0 := by
  intro z
  by_cases u : b = 0
  · subst b
    have v : binaryX x a 0 = 0 := congrFun z 0
    have ha : a ≠ 0 := p.resolve_right (not_not.mpr rfl)
    simp [binaryX,ha] at v
  apply affine_free h s (b⁻¹*a)
  rw [onLine,← inv_mul_cancel₀ u,homogeneous,z,smul_zero]

end Marked

end
end EPI.Incidence
