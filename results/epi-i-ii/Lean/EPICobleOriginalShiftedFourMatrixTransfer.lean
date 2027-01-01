import EPICobleRosterGoodReduction
import Mathlib.Tactic.Ring
/-! The four translated cases of Prop.13.2, as a single symbolic family indexed by varpi. This
is exactly the old PaperIFiveSextic.shiftedMatrix; no determinant/rank is evaluated. The
statement is the pair-row matrix for a translated normalization coordinate and seam z'=(y+1)^2,
so the actual translated-family geometry is a separate hypothesis of its use in Prop.13.1. -/
noncomputable section
namespace EPI.Roster
open EPIPaperISexticProj Polynomial Matrix
open scoped Polynomial BigOperators
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨PaperIFiveSextic.prime1021⟩

theorem actual_branch_unit_reduction (i : ActualE0BranchIndex) :
    reduce (model.branch i)≠0 := by
  rw [model.branch_residue]
  exact PaperIFiveSextic.nonzero20 i

def shiftedIntegralTerm (a : O) (ha : reduce a≠0) (w j : ℕ) : O :=
  (a+1)^(2*j)*(↑(unitFromNonzeroReduction a ha)⁻¹ : O)^(2*w)

theorem map_shiftedIntegralTerm {K : Type*} [Field K] (f : O→+*K)
    (a : O) (ha : reduce a≠0) (w j : ℕ) :
    f (shiftedIntegralTerm a ha w j)=
      (f a+1)^(2*j)*((f a)⁻¹)^(2*w) := by
  simp only [shiftedIntegralTerm,map_mul,map_pow,map_add,map_one,map_units_inv,unitFromNonzeroReduction_val]

def originalShiftedIntegralMatrix (w : ℕ) : Matrix ActualE0PairIndex (Fin (3*w+1)) O :=
  fun i j => shiftedIntegralTerm (model.branch (false,i)) (actual_branch_unit_reduction (false,i)) w j.val -
    shiftedIntegralTerm (model.branch (true,i)) (actual_branch_unit_reduction (true,i)) w j.val

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
def originalShiftedFieldMatrix (w : ℕ) : Matrix ActualE0PairIndex (Fin (3*w+1)) K :=
  fun i j => ((embed K (model.branch (false,i)))+1)^(2*j.val)*
        ((embed K (model.branch (false,i)))⁻¹)^(2*w) -
      ((embed K (model.branch (true,i)))+1)^(2*j.val)*
        ((embed K (model.branch (true,i)))⁻¹)^(2*w)

theorem original_shifted_integral_matrix_embed (w : ℕ) :
    (originalShiftedIntegralMatrix w).map (embed K)=originalShiftedFieldMatrix K w := by
  ext i j
  change (embed K) (shiftedIntegralTerm (model.branch (false,i)) _ w j.val -
    shiftedIntegralTerm (model.branch (true,i)) _ w j.val)=_
  rw [map_sub,map_shiftedIntegralTerm,map_shiftedIntegralTerm]
  rfl

omit K [Field K] [CharZero K] [IsAlgClosed K] in
theorem original_shifted_integral_matrix_reduce (w : ℕ) :
    (originalShiftedIntegralMatrix w).map reduce=PaperIFiveSextic.shiftedMatrix w := by
  ext i j
  change reduce (shiftedIntegralTerm (model.branch (false,i)) _ w j.val -
    shiftedIntegralTerm (model.branch (true,i)) _ w j.val)=_
  rw [map_sub,map_shiftedIntegralTerm,map_shiftedIntegralTerm,model.branch_residue,model.branch_residue]
  rfl

theorem original_shifted_matrix_rank_transfer (w : ℕ) :
    (PaperIFiveSextic.shiftedMatrix w).rank≤(originalShiftedFieldMatrix K w).rank := by
  rw [←original_shifted_integral_matrix_reduce,←original_shifted_integral_matrix_embed K]
  exact rank_reduction_le_algebraic_embedding _

def originalTranslatedJZero (w : ℕ) (a : K) (g : K[X]) : K :=
  g.eval ((a+1)^2)/(a^2)^w

omit [CharZero K] [IsAlgClosed K] in
theorem originalTranslatedJZero_monomial (w j : ℕ) (a : K) :
    originalTranslatedJZero K w a (Polynomial.X^j)=
      (a+1)^(2*j)*(a⁻¹)^(2*w) := by
  rw [originalTranslatedJZero,Polynomial.eval_X_pow,div_eq_mul_inv,←pow_mul,←pow_mul,←inv_pow]

theorem original_shifted_matrix_entry_is_translated_JZero (w : ℕ)
    (i : ActualE0PairIndex) (j : Fin (3*w+1)) :
    originalShiftedFieldMatrix K w i j =
      originalTranslatedJZero K w (embed K (model.branch (false,i))) (Polynomial.X^j.val) -
      originalTranslatedJZero K w (embed K (model.branch (true,i))) (Polynomial.X^j.val) := by
  rw [originalTranslatedJZero_monomial K,originalTranslatedJZero_monomial K]
  rfl

theorem original_shifted_matrix_mulVec_is_translated_JZero (w : ℕ)
    (x : Fin (3*w+1)→K) (i : ActualE0PairIndex) :
    (originalShiftedFieldMatrix K w *ᵥ x) i =
      originalTranslatedJZero K w (embed K (model.branch (false,i)))
        (∑ j : Fin (3*w+1),Polynomial.C (x j)*Polynomial.X^j.val) -
      originalTranslatedJZero K w (embed K (model.branch (true,i)))
        (∑ j : Fin (3*w+1),Polynomial.C (x j)*Polynomial.X^j.val) := by
  change (∑ j,originalShiftedFieldMatrix K w i j*x j)=_
  simp_rw [original_shifted_matrix_entry_is_translated_JZero K,originalTranslatedJZero,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X_pow,
    div_eq_mul_inv,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end EPI.Roster
