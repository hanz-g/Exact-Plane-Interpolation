import EPI.EndpointRows

/-! Triangular action of a coordinate multiplier on the homogeneous
pieces of a translated polynomial. Negative rows are zero. -/
namespace EPI.Endpoint
open BiranII Module LinearMap
noncomputable section
set_option autoImplicit false

open EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {f g : R K} {i : Fin 2} {s u : ℕ}

theorem top_variable (i : Fin 2) (s : ℕ) (f : R K) :
    top (s+1) (X i * f) = X i * top s f := by
  induction f using MvPolynomial.induction_on' with
  | add a b ha hb =>
    rw [mul_add,map_add,map_add,ha,hb,mul_add]
  | monomial d c =>
    have u : (monomial d c).IsHomogeneous d.degree := isHomogeneous_monomial c rfl
    rw [top,top,homogeneousComponent_of_mem ((isHomogeneous_X K i).mul u),
      homogeneousComponent_of_mem u,Nat.add_comm 1]
    split <;> split <;> first | rfl | omega | simp

theorem top_variable_zero (i : Fin 2) (f : R K) :
    top 0 (X i * f) = 0 := by
  rw [top,homogeneousComponent_zero]
  change C (constantCoeff (X i * f)) = 0
  simp

theorem top_suppressed (p : K × K) (h : f ∈ markedIdeal p ^ s) (a : u < s) :
    top u (shift p f) = 0 := by
  rw [marked_iff] at h
  apply MvPolynomial.ext
  intro d
  rw [top,coeff_homogeneousComponent]
  split
  · next e =>
      rw [degree_eq d] at e
      simpa using h (d 0) (d 1) (by omega)
  · simp

theorem translated_axis (p : K × K) (i : Fin 2) (f : R K) (j : ℕ) :
    top j (shift p (X i * f)) =
    top j (X i * shift p f) + C (markCoordinate p i) * top j (shift p f) := by
  rw [map_mul,shift_X,add_mul,map_add,← smul_eq_C_mul,map_smul,smul_eq_C_mul]

end
end EPI.Endpoint
