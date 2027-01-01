import EPI.LineFactor

/-! The two reducible conics in the pencil of a quartet in linear general
position. The second restricts nontrivially to the first edge. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

structure General (a b c d : K × K) : Prop where
  abc : area a b c ≠ 0
  abd : area a b d ≠ 0
  cda : area c d a ≠ 0
  cdb : area c d b ≠ 0

def P (a b c d : K × K) := eqn a b * eqn c d
def Q (a b c d : K × K) := eqn a c * eqn b d

structure Fits (a b c d : K × K) (m : ℕ) (f : R K) : Prop where
  one : f ∈ markedIdeal a ^ m
  two : f ∈ markedIdeal b ^ m
  three : f ∈ markedIdeal c ^ m
  four : f ∈ markedIdeal d ^ m

theorem Fits.sub (h : Fits a b c d m f) (k : Fits a b c d m g) :
    Fits a b c d m (f-g) :=
  ⟨sub_mem h.one k.one,sub_mem h.two k.two,sub_mem h.three k.three,sub_mem h.four k.four⟩

theorem Fits.left (h : Fits a b c d m f) (g : R K) : Fits a b c d m (g*f) :=
  ⟨Ideal.mul_mem_left _ g h.one,Ideal.mul_mem_left _ g h.two,
    Ideal.mul_mem_left _ g h.three,Ideal.mul_mem_left _ g h.four⟩

theorem Fits.pow (h : Fits a b c d 1 f) (m : ℕ) : Fits a b c d m (f^m) := by
  obtain ⟨a,b,c,d⟩ := h
  simp only [pow_one] at a b c d
  exact ⟨Ideal.pow_mem_pow a m,Ideal.pow_mem_pow b m,Ideal.pow_mem_pow c m,Ideal.pow_mem_pow d m⟩

theorem P_fits (a b c d : K × K) : Fits a b c d 1 (P a b c d) := by
  constructor <;> rw [pow_one]
  · exact Ideal.mul_mem_right _ _ (eqn_mem _ _)
  · exact Ideal.mul_mem_right _ _ (eqn_mem_right _ _)
  · exact Ideal.mul_mem_left _ _ (eqn_mem _ _)
  · exact Ideal.mul_mem_left _ _ (eqn_mem_right _ _)

theorem Q_fits (a b c d : K × K) : Fits a b c d 1 (Q a b c d) := by
  have z := P_fits a c b d
  exact ⟨z.one,z.three,z.two,z.four⟩

theorem P_degree (h : General a b c d) : (P a b c d).totalDegree = 2 := by
  rw [P,totalDegree_mul_of_isDomain (nonzero h.abc) (nonzero h.cda),
    PlaneLine.degree h.abc,PlaneLine.degree h.cda]

theorem P_nonzero (h : General a b c d) : P a b c d ≠ 0 :=
  mul_ne_zero (nonzero h.abc) (nonzero h.cda)

theorem Q_le (a b c d : K × K) : (Q a b c d).totalDegree ≤ 2 :=
  (totalDegree_mul ..).trans (Nat.add_le_add (degree_le _ _) (degree_le _ _))

theorem Q_restrict (h : General a b c d) : restrict a b (Q a b c d) ≠ 0 := by
  rw [Q,map_mul]
  apply mul_ne_zero
  · intro e
    have t := value a b (eqn a c) 1
    rw [ends,eval_eqn,e,Polynomial.eval_zero] at t
    exact h.abc (by rw [show area a b c = -area a c b by unfold area;ring,← t,neg_zero])
  intro e
  have t := value a b (eqn b d) 0
  rw [starts,eval_eqn,e,Polynomial.eval_zero] at t
  exact h.abd (by rw [cycle];exact t.symm)

end
end EPI.Quartet
