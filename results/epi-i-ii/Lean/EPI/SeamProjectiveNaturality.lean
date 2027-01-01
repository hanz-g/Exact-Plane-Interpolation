import EPI.SeamProjectiveLocalize

/-! The transition identities invert and commute with any change of coefficient ring. -/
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

theorem RelatedRows.map (p : RelatedRows U V α β k) (τ : A →+* B) :
    RelatedRows (U.map τ) (V.map τ) (τ α) (τ β) (τ k) := by
  have a := congrArg τ (p.left 1 0)
  have b := congrArg τ (p.left 0 1)
  have c := congrArg τ (p.right 1 0)
  have d := congrArg τ (p.right 0 1)
  simp only [Matrix2.left,Matrix2.right,mul_one,mul_zero,zero_add,add_zero,map_add,map_mul]
    at a b c d
  refine ⟨?_,?_,p.factor.map τ,p.scale.map τ,?_,?_⟩
  · rw [Matrix2.map_det]
    exact p.src.map _
  · rw [Matrix2.map_det]
    exact p.tgt.map _
  · intro x y
    simp only [Matrix2.left,Matrix2.map]
    linear_combination x*a + y*b
  intro x y
  simp only [Matrix2.right,Matrix2.map]
  linear_combination x*c + y*d

theorem RelatedRows.inverse {a b r : A} (p : RelatedRows U V α β k)
    (h : α*a = 1) (t : b = -a*β) (l : k*r = 1) : RelatedRows V U a b r := by
  have q (x y : A) : α*(a*x+b*y)+β*y = x := by
    rw [t,mul_add,← mul_assoc,h,one_mul,← mul_assoc,← mul_assoc,mul_neg,h]
    ring
  refine ⟨p.tgt,p.src,IsUnit.of_mul_eq_one_right _ h,IsUnit.of_mul_eq_one_right _ l,?_,?_⟩
  · intro x y
    apply p.scale.mul_left_cancel
    rw [← mul_assoc k r,l,one_mul,← p.left,q]
  intro x y
  apply p.scale.mul_left_cancel
  rw [← mul_assoc k r,l,one_mul,← p.right,q]
end
end EPI.Incidence.Coble.ProjectiveRows
