import EPI.SmoothPath

/-! At parameter zero the universal secant is the directional derivative. At every parameter it satisfies the exact translated identity without dividing by a scalar. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

theorem path_first (u : Fin 2 → K) (f : R K) : (path u f).coeff 1 = direction u f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp [path_C,direction]
  | add f g l r =>
    rw [map_add,Polynomial.coeff_add,l,r]
    simp [direction,mul_add,sum_add_distrib]
  | mul_X f i b =>
    rw [map_mul,path_X,mul_add,← mul_assoc,Polynomial.coeff_add,
      Polynomial.coeff_mul_C,Polynomial.coeff_mul_C,Polynomial.coeff_mul_X,path_zero,b,direction_mul]
    have q : direction u (X i) = C (u i) := by
      fin_cases i <;> simp [direction,pderiv_X,Pi.single_apply]
    rw [q]
    ring

theorem secant_zero (u : Fin 2 → K) (f : R K) : secant 0 u f = direction u f := by
  rw [secant,map_zero,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_divX,path_first]

theorem displaced (a : K) (u : Fin 2 → K) (f : R K) :
    shift (move a u) f = f + C a * secant a u f := by
  rw [← atPoint_eq,secant_identity]

end
end EPI.Incidence.Coble.Smoothing
