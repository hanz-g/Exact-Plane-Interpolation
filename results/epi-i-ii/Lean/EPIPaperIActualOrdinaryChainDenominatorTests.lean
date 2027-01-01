import EPIPaperIActualUniformTwoRelationSaturation

/-! Exact denominator regularity for the successive ordinary node
presentations on the SAME old coefficient ring. Here the two powers
are j and r in a=S^j Z, bZ=S^r. The first theorem reads S regular in
that presentation; the second reads the outer Z regular in the
literal swapped-variable presentation; the third reads Z regular
in the reciprocal presentation Z,Y with r=k+2:
 a=Z^(j+1)Y^j, b=Z^(k+1)Y^(k+2).
These are the explicit native two-relation algebras needed for all
later ordinary subdivisions (including the 16/6 setup). We prove
only the exact denominator tests, not a geometric identification of
all later blowup charts or a full semistable family. -/
namespace EPI.Incidence.Coble.OrdinarySubdivision
noncomputable section
set_option autoImplicit false
open Polynomial
universe u
variable {A : Type u} [CommRing A]


private theorem polynomial_C_left_regular {Q : Type u} [CommRing Q]
    {q : Q} (h : IsLeftRegular q) : IsLeftRegular (C q : Q[X]) := by
  intro P Q' hPQ
  ext i
  exact h (by simpa only [coeff_C_mul] using congrArg (fun f : Q[X] => f.coeff i) hPQ)

theorem actual_ordinary_chain_parameter_denominator_regular
    (a b : A) (j r : ℕ) (hj : j ≠ 0) (hr : r ≠ 0)
    (ha : IsLeftRegular a)
    (hb : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {a}) b)) :
    IsLeftRegular (Ideal.Quotient.mk
      (Ideal.span {C (C a)-X^j*C X,C (C b*X)-X^r}) (X : (A[X])[X])) := by
  let F : (A[X])[X] := C (C a)-X^j*C X
  let G : (A[X])[X] := C (C b*X)-X^r
  let Q := A ⧸ Ideal.span {a}
  let q : A →+* Q := Ideal.Quotient.mk (Ideal.span {a})
  have hF : F.constantCoeff = C a := by
    change (C (C a)-X^j*C X : (A[X])[X]).coeff 0 = _
    rw [coeff_sub,coeff_C_zero,coeff_X_pow_mul',ite_eq_right (not_le.mpr (Nat.pos_of_ne_zero hj)),
      sub_zero]
  have hG : G.constantCoeff = C b*X := by
    change (C (C b*X)-X^r : (A[X])[X]).coeff 0 = _
    rw [coeff_sub,coeff_C_zero,coeff_X_pow,ite_eq_right (Ne.symm hr),sub_zero]
  have hGregular : IsLeftRegular (G.constantCoeff.map q) := by
    rw [hG,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
    exact (polynomial_C_left_regular hb).mul (Polynomial.isRegular_X.left : IsLeftRegular (X : Q[X]))
  exact actual_uniform_two_relation_parameter_regular a F G hF ha hGregular

theorem actual_ordinary_chain_swapped_branch_denominator_regular
    (a b : A) (j r : ℕ) (ha : IsLeftRegular a) :
    IsLeftRegular (Ideal.Quotient.mk
      (Ideal.span {C (C a)-C (X^j)*X,C (C b)*X-C (X^r)}) (X : (A[X])[X])) := by
  let F : (A[X])[X] := C (C a)-C (X^j)*X
  let G : (A[X])[X] := C (C b)*X-C (X^r)
  let Q := A ⧸ Ideal.span {a}
  let q : A →+* Q := Ideal.Quotient.mk (Ideal.span {a})
  have hF : F.constantCoeff = C a := by
    change (C (C a)-C (X^j)*X : (A[X])[X]).coeff 0 = _
    rw [coeff_sub,coeff_C_zero,coeff_mul_X_zero,sub_zero]
  have hG : G.constantCoeff = -(X^r : A[X]) := by
    change (C (C b)*X-C (X^r) : (A[X])[X]).coeff 0 = _
    rw [coeff_sub,coeff_mul_X_zero,coeff_C_zero,zero_sub]
  have hGregular : IsLeftRegular (G.constantCoeff.map q) := by
    rw [hG,Polynomial.map_neg,Polynomial.map_pow,Polynomial.map_X]
    intro P Q' hPQ
    have hNeg : -((X^r : Q[X])*P) = -((X^r : Q[X])*Q') := by
      simpa only [neg_mul] using hPQ
    exact (Polynomial.isRegular_X_pow (R:=Q) r).left (neg_injective hNeg)
  exact actual_uniform_two_relation_parameter_regular a F G hF ha hGregular

theorem actual_ordinary_chain_reciprocal_denominator_regular
    (a b : A) (j k : ℕ) (ha : IsLeftRegular a)
    (hb : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {a}) b)) :
    IsLeftRegular (Ideal.Quotient.mk
      (Ideal.span {C (C a)-X^(j+1)*C (X^j),C (C b)-X^(k+1)*C (X^(k+2))})
      (X : (A[X])[X])) := by
  let F : (A[X])[X] := C (C a)-X^(j+1)*C (X^j)
  let G : (A[X])[X] := C (C b)-X^(k+1)*C (X^(k+2))
  let Q := A ⧸ Ideal.span {a}
  let q : A →+* Q := Ideal.Quotient.mk (Ideal.span {a})
  have hF : F.constantCoeff = C a := by
    change (C (C a)-X^(j+1)*C (X^j) : (A[X])[X]).coeff 0 = _
    rw [coeff_sub,coeff_C_zero,coeff_X_pow_mul',ite_eq_right (not_le.mpr (Nat.succ_pos j)),
      sub_zero]
  have hG : G.constantCoeff = C b := by
    change (C (C b)-X^(k+1)*C (X^(k+2)) : (A[X])[X]).coeff 0 = _
    rw [coeff_sub,coeff_C_zero,coeff_X_pow_mul',ite_eq_right (not_le.mpr (Nat.succ_pos k)),
      sub_zero]
  have hGregular : IsLeftRegular (G.constantCoeff.map q) := by
    rw [hG,Polynomial.map_C]
    exact polynomial_C_left_regular hb
  exact actual_uniform_two_relation_parameter_regular a F G hF ha hGregular

end
end EPI.Incidence.Coble.OrdinarySubdivision
