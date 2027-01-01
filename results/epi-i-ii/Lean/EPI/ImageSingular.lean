import EPI.ImageTangents

/-! The parametrized branch directions and the Euler direction at a mark span three-space. The singular locus consists precisely of the ten marked points. -/
namespace EPI.Incidence.Image
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Module
variable {K : Type*} [Field K] {x : Point K} {F : H 3 K} {P : Fin 3 → K}

theorem branch_nonzero (o : Marked.Open x) (i : Branch) : branch x i ≠ 0 :=
  Function.ne_iff.mpr ((branch_sep o).ne i)

theorem mark_partials (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) (i : Node) :
    ∀ j, eval (mark x i) (pderiv j F) = 0 := by
  let M := Matrix.of (![mark x i,velocity x (i,false),velocity x (i,true)] :
    Fin 3 → Fin 3 → K)
  let g : Fin 3 → K := fun j => eval (mark x i) (pderiv j F)
  have h : IsUnit M := M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (branch_det o i))
  suffices g = 0 from fun j => congrFun this j
  apply Matrix.mulVec_injective_of_isUnit h
  rw [Matrix.mulVec_zero]
  funext j
  fin_cases j
  · change diff (mark x i) F (mark x i) = 0
    rw [diff_euler a.degree,mark_zero a,mul_zero]
  · exact mark_tangent a o s i false
  exact mark_tangent a o s i true

variable [CharZero K]

theorem mark_ne (o : Marked.Open x) (s : value Marked.system x = 0)
    (i : Node) : mark x i ≠ 0 := atPair_ne o s (branch_nonzero o _)

theorem Equation.singular_iff (a : Equation x F) (o : Marked.Open x)
    (s : value Marked.system x = 0) :
    (eval P F = 0 ∧ ∀ j, eval P (pderiv j F) = 0) ↔ OnMark x P := by
  constructor
  · rintro ⟨h,k⟩
    by_contra t
    obtain ⟨j,v⟩ := a.smooth_away o s h t
    exact v (k j)
  rintro ⟨i,b⟩
  obtain ⟨c,e⟩ := b.scale (mark_ne o s i)
  change P = c • mark x i at e
  rw [e,a.degree.eval_smul,mark_zero a,mul_zero]
  exact ⟨rfl,fun j => by rw [a.degree.pderiv.eval_smul,mark_partials a o s,mul_zero]⟩

end
end EPI.Incidence.Image
