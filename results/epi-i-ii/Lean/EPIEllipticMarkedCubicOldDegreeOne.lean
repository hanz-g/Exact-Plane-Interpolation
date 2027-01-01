import EPIEllipticMarkedCubicOldCubics

/-! Sections of degree one on the old component. All endpoint values use the order zero, infinity. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]

def linearValue (q : BinaryForm K 1) (x y : K) :=
  MvPolynomial.eval (![x,y] : Fin 2 → K) q.val

def endpoint (q : BinaryForm K 1) (b : Bool) :=
  if b then linearValue q 1 0 else linearValue q 0 1

theorem linear_value (q : BinaryForm K 1) (x y : K) :
    linearValue q x y = q.val.coeff (binaryCoeffExponent 1 0)*y +
      q.val.coeff (binaryCoeffExponent 1 1)*x := by
  unfold linearValue
  conv_lhs => rw [binaryForm_eq_sum_its_monomials]
  rw [map_sum,Fin.sum_univ_two]
  simp only [binary_monomial_eq_two_powers,map_mul,map_pow,MvPolynomial.eval_C,
    MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one]
  norm_num

theorem linear_by_ends (q : BinaryForm K 1) (x y : K) :
    linearValue q x y = endpoint q false * y + endpoint q true * x := by
  simp [endpoint,linear_value]

theorem linear_ext {p q : BinaryForm K 1} (e : ∀ i, endpoint p i = endpoint q i) :
    p = q := by
  have a := e false
  have b := e true
  simp [endpoint,linear_value] at a b
  apply Subtype.ext
  rw [binaryForm_eq_sum_its_monomials 1 p,binaryForm_eq_sum_its_monomials 1 q,
    Fin.sum_univ_two,Fin.sum_univ_two,a,b]

theorem linear_root {q : BinaryForm K 1} {z : K} :
    linearValue q z 1 = 0 ↔ endpoint q false = -(endpoint q true * z) := by
  rw [linear_by_ends,mul_one,eq_neg_iff_add_eq_zero]

end
end EPI.Elliptic.MarkedCubic
