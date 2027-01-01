import EPI.CuspRows

/-! Factor out the two endpoint conditions from the actual pullback of a degree-twelve form along the homogeneous sextic. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

def summand (c : K) (u : ℕ × ℕ) : H 3 K :=
  C c * MvPolynomial.X 1 ^ u.1 * MvPolynomial.X 2 ^ u.2 *
    MvPolynomial.X 0 ^ (12-(u.1+u.2))

theorem homogeneous_term (j : Fin 55) (c : K) :
    (summand c (col j)).IsHomogeneous 12 := by
  have l := ((isHomogeneous_C_mul_X_pow c (1 : Fin 3) (col j).1).mul
    (isHomogeneous_X_pow 2 (col j).2)).mul (isHomogeneous_X_pow 0 (12-((col j).1+(col j).2)))
  rwa [Nat.add_sub_of_le (col_range j).2] at l

theorem expand_form (h : F.IsHomogeneous 12) (m : affine F ∈ sections (site x) neighbour) :
    F = ∑ j, summand (coefficients (affine F) j) (col j) := by
  apply affine_unique h (IsHomogeneous.sum _ _ _ fun j _ => homogeneous_term j _)
  conv_lhs => rw [expand m]
  simp [exponent,index_monomial,summand,affine,MvPolynomial.algebraMap_eq]

def axis (K : Type*) [Field K] : H 2 K := MvPolynomial.X 0 * MvPolynomial.X 1

def stripped (x : Point K) (c : K) (u : ℕ × ℕ) : H 2 K :=
  axis K ^ (u.1+u.2-8) * (C c * U x ^ u.1 * Image.W x ^ u.2 *
    V x 0 ^ (12-(u.1+u.2)))

theorem pull_term (x : Point K) (j : Fin 55) (c : K) :
    pull x (summand c (col j)) = axis K ^ 8 * stripped x c (col j) := by
  have e : pull x (C c) = C c := (pull x).commutes c
  simp only [summand,map_mul,map_pow,pull_X,e,factor_y,factor_z,stripped]
  rw [← mul_assoc (axis K ^ 8),← pow_add,Nat.add_sub_of_le (col_range j).1,pow_add,
    mul_pow,mul_pow,axis]
  ring

def remainder (x : Point K) (f : R K) := ∑ j, stripped x (coefficients f j) (col j)

theorem pull_remainder (h : F.IsHomogeneous 12) (m : affine F ∈ sections (site x) neighbour) :
    pull x F = axis K ^ 8 * remainder x (affine F) := by
  conv_lhs => rw [expand_form h m]
  simp only [map_sum,pull_term,remainder,mul_sum]

end
end EPI.Incidence.Coble.Cusp
