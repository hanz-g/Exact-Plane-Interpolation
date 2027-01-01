import EPIEllipticMarkedCubicOldDegreeOne

/-! The two restrictions from the degree-one component give a linear equivalence, with an explicit interpolant. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]
open MvPolynomial

def interpolate (a : Bool → K) : BinaryForm K 1 :=
  let X' (i : Fin 2) : BinaryForm K 1 := ⟨X i,X_mem_homogeneousSubmodule _⟩
  a true • X' 0 + a false • X' 1

theorem evaluate_interpolate (a : Bool → K) (x y : K) :
    linearValue (interpolate a) x y = a true * x + a false * y := by
  change eval ![x,y] (a true • X (0:Fin 2) + a false • X 1) = _
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_add,map_mul,eval_C,
    eval_X,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem ends_interpolate (a : Bool → K) : endpoint (interpolate a) = a := by
  funext b
  cases b <;> simp [endpoint,evaluate_interpolate]

def endpoints : BinaryForm K 1 ≃ₗ[K] (Bool → K) where
  toFun := endpoint
  invFun := interpolate
  left_inv p := linear_ext (congrFun (ends_interpolate (endpoint p)))
  right_inv := ends_interpolate
  map_add' p q := by
    funext b
    cases b <;> simp [endpoint,linearValue]
  map_smul' a p := by
    funext b
    cases b <;> simp [endpoint,linearValue,Algebra.smul_def,MvPolynomial.algebraMap_eq]

theorem endpoint_zero (b : Bool) : endpoint (0 : BinaryForm K 1) b = 0 :=
  congrFun (endpoints.map_zero) b

theorem ends_nonzero {p : BinaryForm K 1} {z : K} (hp : p ≠ 0)
    (h : linearValue p z 1 = 0) (hz : z ≠ 0) (b : Bool) : endpoint p b ≠ 0 := by
  have r := linear_root.mp h
  have f : endpoint p true ≠ 0 := by
    intro e
    apply hp
    apply linear_ext
    intro i
    cases i <;> rw [endpoint_zero] <;> simp [e,r]
  cases b
  · rw [r]
    exact neg_ne_zero.mpr (mul_ne_zero f hz)
  · exact f

end
end EPI.Elliptic.MarkedCubic
