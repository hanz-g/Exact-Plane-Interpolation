import EPI.SeamProjectiveUnique

/-! Every triangular overlap carries each section equation by the same unit. The three transition coefficients obey the cocycle identities. -/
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

theorem RelatedRows.identity (h : IsUnit U.det) : RelatedRows U U 1 0 1 := by
  exact ⟨h,h,isUnit_one,isUnit_one,by simp,by simp⟩

theorem RelatedRows.trans (p : RelatedRows U V α β k) (q : RelatedRows V W u w l) :
    RelatedRows U W (u*α) (u*β+w) (l*k) := by
  have t (x y : A) : u*α*x+(u*β+w)*y = u*(α*x+β*y)+w*y := by ring
  refine ⟨p.src,q.tgt,q.factor.mul p.factor,q.scale.mul p.scale,fun x y => ?_,fun x y => ?_⟩
  · rw [t,q.left,p.left,mul_assoc]
  rw [t,q.right,p.right,mul_assoc]

theorem RelatedRows.cocycle {a b c : A} (p : RelatedRows U V α β k)
    (q : RelatedRows V W u w l) (r : RelatedRows U W a b c) :
    a = u*α ∧ b = u*β+w ∧ c = l*k :=
  r.unique (p.trans q)

theorem RelatedRows.section (p : RelatedRows U V α β k) (f x y : A) :
    sectionEq V f (α*x+β*y) y = k*sectionEq U f x y := by
  rw [section_value,section_value,p.left,p.right]
  ring

theorem RelatedRows.glues (p : RelatedRows U V α β k) (f : Fin 11 → A) :
    Glues f U V α β := by
  constructor
  · intro j
    rw [act,area_direction,p.section,direction_zero,mul_zero,neg_zero]
  rw [act,area_pole,p.left,(images U 0).2.2.1,mul_zero]
end
end EPI.Incidence.Coble.ProjectiveRows
