import EPI.VaryChart

/-! Nine node identifications use only the first twenty-two equations. The eleven pair relations play no role. -/
namespace EPI.Incidence.Coble.Deform
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge BiranII EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L S : Type*} [Field K] [Field L] [CommRing S] {π : Place S K L}
variable {x : Point K} {x' : Point L} {e : FieldOfDefinition →+* K}
variable {f p q j : R K} {f' p' q' j' : R L} {m n d : ℕ}


theorem crossing (h : Marked.Unpaired x) (i : Fin 9) :
    Term.atPoint x (Marked.cross Marked.X i) = 0 ∧
      Term.atPoint x (Marked.cross Marked.Z i) = 0 := by
  have u := h ⟨4+2*i.val,by omega⟩
  have v := h ⟨5+2*i.val,by omega⟩
  fin_cases i <;> exact ⟨u,v⟩

theorem same (h : Marked.Open x) (v : Marked.Unpaired x) (i : Fin 9) :
    let a := onLine x (Term.atPoint x (Marked.left i))
    let b := onLine x (Term.atPoint x (Marked.right i))
    a 1 ≠ 0 ∧ b 1 ≠ 0 ∧ b 1 • a = a 1 • b := by
  dsimp only
  rw [evaluate,evaluate]
  refine ⟨(h.chart i).1,(h.chart i).2,?_⟩
  obtain ⟨s,t⟩ := crossing v i
  funext j
  fin_cases j <;> simp only [Pi.smul_apply,smul_eq_mul]
  · exact (mul_comm _ _).trans ((sub_eq_zero.mp s).trans (mul_comm _ _))
  · exact mul_comm _ _
  exact (mul_comm _ _).trans ((sub_eq_zero.mp t).trans (mul_comm _ _))

end
end EPI.Incidence.Coble.Deform
