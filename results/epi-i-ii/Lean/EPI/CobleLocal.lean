import EPI.CobleNorm

/-! The constant and linear coefficients of a translated affine equation are exactly its value and partial derivatives in the marked chart. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {p : K × K} {f g : R K} {m n : ℕ}

open Image

theorem shift_equation (p : K × K) (v : Fin 2 → K) (f : R K) :
    aeval (vary 0 v) (shift p f) = aeval (vary (markCoordinate p) v) f := by
  suffices (aeval (vary 0 v)).comp (shift p).toAlgHom = aeval (vary (markCoordinate p) v)
      from DFunLike.congr_fun this f
  apply MvPolynomial.algHom_ext
  intro i
  change aeval (vary 0 v) (shift p (MvPolynomial.X i)) = aeval (vary (markCoordinate p) v) (MvPolynomial.X i)
  simp only [shift_X,map_add,aeval_X,aeval_C]
  apply TrivSqZeroExt.ext
  · change 0+markCoordinate p i = _
    exact zero_add _
  change v i + 0 = v i
  exact add_zero _

theorem first_coeff (p : K × K) (f : R K) (i : Fin 2) :
    (shift p f).coeff 0 = eval (markCoordinate p) f ∧
      (shift p f).coeff (Finsupp.single i 1) = eval (markCoordinate p) (pderiv i f) := by
  have e := shift_equation p (Pi.single i 1) f
  rw [aeval_jet,aeval_jet,diff_at_basis,diff_at_basis,eval_zero] at e
  constructor
  · exact congrArg TrivSqZeroExt.fst e
  have q := congrArg TrivSqZeroExt.snd e
  simpa [constantCoeff_eq,coeff_pderiv] using q

theorem mem_one : f ∈ markedIdeal p ^ 1 ↔ eval (markCoordinate p) f = 0 := by
  rw [marked_iff,← (first_coeff p f 0).1]
  constructor
  · intro h
    simpa [EPI.PolynomialJet.index] using h 0 0 (by decide)
  intro h i j t
  have a : i = 0 := by omega
  have b : j = 0 := by omega
  simpa [a,b,EPI.PolynomialJet.index] using h

theorem mem_two : f ∈ markedIdeal p ^ 2 ↔ eval (markCoordinate p) f = 0 ∧
    ∀ i, eval (markCoordinate p) (pderiv i f) = 0 := by
  constructor
  · intro h
    refine ⟨mem_one.mp (Ideal.pow_le_pow_right (by decide : 1 ≤ 2) h),fun i => ?_⟩
    rw [← (first_coeff p f i).2]
    exact low h _ (by simp)
  rintro ⟨y,u⟩
  rw [marked_iff]
  intro i j t
  rcases (show i=0 ∧ j=0 ∨ i=0 ∧ j=1 ∨ i=1 ∧ j=0 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [EPI.PolynomialJet.index] using (first_coeff p f 0).1.trans y
  · simpa [EPI.PolynomialJet.index] using (first_coeff p f 1).2.trans (u _)
  simpa [EPI.PolynomialJet.index] using (first_coeff p f 0).2.trans (u _)

end
end EPI.Incidence.Coble
