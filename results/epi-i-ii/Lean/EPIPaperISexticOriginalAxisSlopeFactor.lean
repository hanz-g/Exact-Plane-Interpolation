import EPIPaperISexticOriginalAxisExactDehom

/-! Literal division by the original axis coordinate. This uses its full
dehomogenized equation, not a Jacobian criterion for a chart of another curve. -/
noncomputable section
namespace EPIPaperISexticProj

universe u
variable (K : Type u) [Field K]

private abbrev s : MvPolynomial (Fin 2) K := MvPolynomial.X 0
private abbrev t : MvPolynomial (Fin 2) K := MvPolynomial.X 1
private abbrev C : K →+* MvPolynomial (Fin 2) K := MvPolynomial.C

def literalOriginalAxisContactPred (b : Bool) : ℕ := if b then 1 else 3

def literalOriginalAxisSlopeFactor (b : Bool) : MvPolynomial (Fin 2) K :=
  if b then
    -C K 62742241*(t K)^5 - 1 + C K 64825464*s K*(t K)^3 -
      C K 2083136*(s K)^2*t K - C K 5277319168*(s K)^5
  else
    -C K 62742241 - (t K)^5 + C K 64825464*s K*t K -
      C K 2083136*(s K)^2*(t K)^2 - C K 5277319168*(s K)^5

theorem literalOriginalAxisEquation_split (b : Bool) :
    literalOriginalAxisEquation K b =
      (t K)^(literalOriginalAxisContactPred b + 1) + s K * literalOriginalAxisSlopeFactor K b := by
  cases b
  · rw [literalOriginalAxisEquation_B]
    change _ = (t K)^4 + s K * _
    unfold literalOriginalAxisSlopeFactor
    rw [ite_eq_right (by decide : ¬ false = true)]
    ring
  · rw [literalOriginalAxisEquation_C]
    change _ = (t K)^2 + s K * _
    unfold literalOriginalAxisSlopeFactor
    rw [ite_eq_left (rfl : true = true)]
    ring

theorem literalOriginalAxisSlopeFactor_origin_B :
    literalOriginalAxisOrigin K (literalOriginalAxisSlopeFactor K false) = -(62742241 : K) := by
  simp [literalOriginalAxisSlopeFactor, literalOriginalAxisOrigin]

theorem literalOriginalAxisSlopeFactor_origin_C :
    literalOriginalAxisOrigin K (literalOriginalAxisSlopeFactor K true) = -(1 : K) := by
  simp [literalOriginalAxisSlopeFactor, literalOriginalAxisOrigin]

theorem literalOriginalAxisSlopeFactor_eq_partial (b : Bool) :
    literalOriginalAxisOrigin K (literalOriginalAxisSlopeFactor K b) =
      literalOriginalAxisOrigin K (MvPolynomial.pderiv 0 (literalOriginalAxisEquation K b)) := by
  cases b
  · exact (literalOriginalAxisSlopeFactor_origin_B K).trans
      (literalOriginalAxisOrigin_linear_B K).symm
  · exact (literalOriginalAxisSlopeFactor_origin_C K).trans
      (literalOriginalAxisOrigin_linear_C K).symm

theorem literalOriginalAxisSlopeFactor_origin_ne_zero [CharZero K] (b : Bool) :
    literalOriginalAxisOrigin K (literalOriginalAxisSlopeFactor K b) ≠ 0 :=
  fun h => literalOriginalAxisOrigin_linear_ne_zero K b
    ((literalOriginalAxisSlopeFactor_eq_partial K b).symm.trans h)

end EPIPaperISexticProj
