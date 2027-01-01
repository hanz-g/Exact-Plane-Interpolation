import EPIEllipticMarkedCubicOldJetReadback

/-! A nonzero horizontal cubic and the value of the vertical cubic at the marked origin certify both tangent directions at once. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.CobleOppositeRuling
open scoped Matrix
variable {K : Type*} [Field K]

variable {X Y : BinaryForm K 3} {o : K}

theorem middle_ne (a : value X 0 1 = 0) (b : value X 1 0 = 0) (x : X ≠ 0)
    (u : o ≠ 0) (h : value X o 1 = 0) : term X 1 ≠ 0 ∧ term X 2 ≠ 0 := by
  rw [middle_terms X a b] at h
  have c : term X 1 = 0 → term X 2 = 0 → False := by
    intro i j
    apply x
    simp [cubic_value] at a b
    apply Subtype.ext
    rw [binaryForm_eq_sum_its_monomials 3 X, Fin.sum_univ_four]
    unfold term at a b i j
    simp [a,b,i,j]
  constructor
  · intro e
    rw [e,zero_mul,zero_add] at h
    exact c e ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ u))
  · intro e
    rw [e,zero_mul,add_zero] at h
    exact c ((mul_eq_zero.mp h).resolve_right u) e

theorem old_distinct (a : value X 0 1 = 0 ∧ value Y 0 1 = 0)
    (b : value X 1 0 = 0 ∧ value Y 1 0 = 0) (x : X ≠ 0)
    (u : o ≠ 0) (h : value X o 1 = 0) (k : value Y o 1 ≠ 0) :
    term X 1 * term Y 2 ≠ term X 2 * term Y 1 := by
  intro e
  apply mul_ne_zero (middle_ne a.1 b.1 x u h).1 k
  rw [middle_terms X a.1 b.1] at h
  rw [middle_terms Y a.2 b.2]
  linear_combination term Y 1 * h + o^2 * e

end
end EPI.Elliptic.MarkedCubic
