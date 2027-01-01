import EPI.SeamProjectiveUnits

/-! The unit, slope and translation are unique and their determinants satisfy the line bundle identity. -/
namespace EPI.Incidence.Coble.ProjectiveRows
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open MvPolynomial Bridge
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {n m : ℕ}
variable {P Q : Matrix2 K} {F G : Bin K} {e : FieldOfDefinition →+* K}
variable {v : Fin (11+1) → K} {f : Fin 11 → K} {c d : K}

variable {U : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {V W : Matrix2 A} {S' T' : Bin A} {α β k l u w : A} {σ : K →+* A}

theorem RelatedRows.scalar_formula (p : RelatedRows U V α β k) :
    V.det = k*(V.s*U.t - V.q*U.r) := by
  have s := p.left 0 1
  have t := p.right 0 1
  simp only [Matrix2.left,Matrix2.right,mul_one,mul_zero,zero_add] at s t
  unfold Matrix2.det
  linear_combination V.s*t-V.q*s

theorem RelatedRows.unique (p : RelatedRows U V α β k) (q : RelatedRows U V u w l) :
    α = u ∧ β = w ∧ k = l := by
  have t := p.tgt
  rw [p.scalar_formula] at t
  have h : k = l := (isUnit_of_mul_isUnit_right t).mul_right_cancel
    (p.scalar_formula.symm.trans q.scalar_formula)
  subst l
  have f (x y : A) : α*x+β*y = u*x+w*y := by
    apply p.tgt.mul_left_cancel
    have r := (p.left x y).trans (q.left x y).symm
    have s := (p.right x y).trans (q.right x y).symm
    unfold Matrix2.left at r
    unfold Matrix2.right at s
    unfold Matrix2.det
    linear_combination V.t*r-V.r*s
  exact ⟨by simpa using f 1 0,by simpa using f 0 1,rfl⟩

theorem RelatedRows.det (p : RelatedRows U V α β k) :
    α*V.det = k^2*U.det := by
  have l := p.left 1 0
  have r := p.right 1 0
  have f := p.left 0 1
  have g := p.right 0 1
  simp only [Matrix2.left,Matrix2.right,mul_one,mul_zero,zero_add,add_zero] at l r f g
  unfold Matrix2.det
  linear_combination (V.q*β+V.t)*l - (V.s*β+V.r)*r + k*U.s*g - k*U.q*f
end
end EPI.Incidence.Coble.ProjectiveRows
