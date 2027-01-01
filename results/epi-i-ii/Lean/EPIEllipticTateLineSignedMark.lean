import EPIEllipticTateLineReflection

/-! Agreement at the mark and opposite signs at its negative. No exceptional case is required at a point of order two. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {q : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}


omit [CompleteSpace K] [IsUltrametricDist K] in
theorem left_unit (q z : Kˣ) : left q 1 z = tateTheta (q^2) (-z) := by
  simp [left]

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem right_unit (q z : Kˣ) : right q 1 z = tateTheta (q^2) (q*(-z)) := by
  simp [right]

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem at_mark (q : Kˣ) (p : Kˣ) :
    left q p p = left q 1 p ∧ right q p p = right q 1 p := by
  have e : (p^2)⁻¹*p = p⁻¹ := by rw [sq,mul_inv,mul_assoc,inv_mul_cancel,mul_one]
  rw [left_unit,right_unit,left,right,neg_mul,neg_mul,mul_assoc q,e,
    ← mul_neg,← inv_neg,reflect q]
  have h := mirror (q^2) (-p)
  rw [Units.val_neg,neg_mul,neg_inj] at h
  exact ⟨h,rfl⟩

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem at_negative (q : Kˣ) (p : Kˣ) :
    left q p (-p) = -tateTheta (q^2) p ∧
      right q p (-p) = tateTheta (q^2) (q*p) := by
  have e : (p^2)⁻¹*p = p⁻¹ := by rw [sq,mul_inv,mul_assoc,inv_mul_cancel,mul_one]
  rw [left,right,neg_mul_neg,neg_mul_neg,mul_assoc q,e,reflect q]
  exact ⟨mirror (q^2) p,rfl⟩

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem det_mark (q : Kˣ) (p : Kˣ) : det q p p = 0 := by
  rw [det,(at_mark q p).1,(at_mark q p).2,mul_comm,sub_self]

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem det_negative (q : Kˣ) (p : Kˣ) :
    det q p (-p) = 2 * tateTheta (q^2) p * tateTheta (q^2) (q*p) := by
  rw [det,(at_negative q p).1,(at_negative q p).2,left_unit,right_unit,neg_neg]
  ring

end
end EPI.Elliptic.TateLine
