import EPIEllipticMarkedCubicTangentRatio
import EPICobleHomogeneousBinaryCoefficientBasis

/-! The sections of the old projective line through both contacts have exactly the two middle terms. Use the same homogeneous binary sections as the geometric ruling. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]

def value (p : BinaryForm K 3) (x y : K) :=
  MvPolynomial.eval (![x,y] : Fin 2 → K) p.val

def term (p : BinaryForm K 3) (j : Fin 4) :=
  p.val.coeff (binaryCoeffExponent 3 j)

theorem cubic_value (p : BinaryForm K 3) (x y : K) :
    value p x y = term p 0*y^3 + term p 1*x*y^2 + term p 2*x^2*y + term p 3*x^3 := by
  unfold value
  conv_lhs => rw [binaryForm_eq_sum_its_monomials]
  rw [map_sum,Fin.sum_univ_four]
  simp only [binary_monomial_eq_two_powers,map_mul,map_pow,MvPolynomial.eval_C,
    MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one]
  norm_num [term]

theorem middle_terms (p : BinaryForm K 3) (a : value p 0 1 = 0)
    (b : value p 1 0 = 0) (x : K) :
    value p x 1 = term p 1*x + term p 2*x^2 := by
  simp [cubic_value] at a b
  simp [cubic_value,a,b]

end
end EPI.Elliptic.MarkedCubic
