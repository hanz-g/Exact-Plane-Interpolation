import EPI.SeamProjectiveLocal

/-! The actual linear forms on a normal plane, with their common unit multiplier under substitution. -/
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

def first (U : Matrix2 A) : Bin A := C U.s*X 0 + C U.r*X 1
def second (U : Matrix2 A) : Bin A := C U.q*X 0 + C U.t*X 1
def row (U : Matrix2 A) (c : A) := second U - C c * first U
def substitution (a b : A) : Bin A →+* Bin A := plug (C a*X 0+C b*X 1) (X 1)

theorem sub_first (p : RelatedRows U V α β k) :
    substitution α β (first V) = C k * first U := by
  have a := congrArg (C (σ:=Fin 2)) (p.left 1 0)
  have b := congrArg (C (σ:=Fin 2)) (p.left 0 1)
  simp only [Matrix2.left,mul_one,mul_zero,add_zero,zero_add,map_add,map_mul] at a b
  simp [substitution,first,plug]
  linear_combination X 0*a+X 1*b

theorem sub_second (p : RelatedRows U V α β k) :
    substitution α β (second V) = C k * second U := by
  have a := congrArg (C (σ:=Fin 2)) (p.right 1 0)
  have b := congrArg (C (σ:=Fin 2)) (p.right 0 1)
  simp only [Matrix2.right,mul_one,mul_zero,add_zero,zero_add,map_add,map_mul] at a b
  simp [substitution,second,plug]
  linear_combination X 0*a+X 1*b

theorem sub_row (p : RelatedRows U V α β k) (c : A) :
    substitution α β (row V c) = C k * row U c := by
  have y : substitution α β (C c) = C c := by simp [substitution,plug]
  rw [row,map_sub,map_mul,sub_first p,sub_second p,y,row]
  ring
end
end EPI.Incidence.Coble.ProjectiveRows
