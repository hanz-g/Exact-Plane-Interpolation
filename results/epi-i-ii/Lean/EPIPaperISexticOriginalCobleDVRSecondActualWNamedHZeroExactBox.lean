import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroBound
import EPIPaperISexticOriginalCobleDVRSecondActualWNamedHZeroMonomialGlue

/-! The actual named W global sections have exactly the full box of
polynomials, not just an upper bound. The inverse is assembled from
genuine globally glued monomials on the same four cells. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPIPaperI.CobleSecondBlowupChart OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry Polynomial BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev M (h q : ℕ) := originalCobleWNamedBidegreeLine K (v K) (z K) h q
private abbrev R (h q : ℕ) := originalActualWNamedHZeroCellCoordinate K h q originalActualWNamedFiniteCell

omit [CharZero K] [IsAlgClosed K] in
private def dc (i j : ℕ) : (K[X])[X] →ₗ[K] K where
  toFun p := (p.coeff j).coeff i
  map_add' p f := by
    change ((p + f).coeff j).coeff i = (p.coeff j).coeff i + (f.coeff j).coeff i
    rw [Polynomial.coeff_add,Polynomial.coeff_add]
  map_smul' c p := by
    change ((c • p).coeff j).coeff i = c • (p.coeff j).coeff i
    exact (congrArg (fun a : K[X] => a.coeff i)
      (AddMonoidAlgebra.coeff_smul_apply c p j)).trans
        (AddMonoidAlgebra.coeff_smul_apply c (p.coeff j) i)

theorem original_actual_W_named_HZero_box_map_surjective (h q : ℕ) :
    Function.Surjective (originalActualWNamedHZeroCoefficientBoxMap K h q) := by
  classical
  let _ := originalActualWNamedHZeroModule K h q
  have hMono (w : Grid h q) : ∃ s : Γ(M K h q,⊤),
      R K h q s=actualWNamedMonomial K w.1 w.2 :=
    original_actual_W_named_monomial_global_section K h q w.1 w.2
      (Nat.le_of_lt_succ w.1.isLt) (Nat.le_of_lt_succ w.2.isLt)
  choose s hs using hMono
  intro p
  let a (w : Grid h q) := (p.val.coeff w.2).coeff w.1
  let t : Γ(M K h q,⊤) := ∑ w : Grid h q, a w • s w
  refine ⟨t,?_⟩
  apply (coefficientBoxLinearEquiv K h q).injective
  funext w
  change dc K w.1 w.2 (R K h q t)=a w
  let E := (dc K w.1 w.2).comp (R K h q)
  change E (∑ w' : Grid h q, a w' • s w')=a w
  rw [map_sum,Finset.sum_eq_single w]
  · rw [E.map_smul]
    change a w • dc K w.1 w.2 (R K h q (s w))=a w
    rw [hs w]
    change a w • ((actualWNamedMonomial K w.1 w.2).coeff w.2).coeff w.1=a w
    rw [actual_W_named_monomial_double_coefficient]
    simp
  · intro w' _ hn
    rw [E.map_smul]
    change a w' • dc K w.1 w.2 (R K h q (s w'))=0
    rw [hs w']
    change a w' • ((actualWNamedMonomial K w'.1 w'.2).coeff w.2).coeff w.1=0
    rw [actual_W_named_monomial_double_coefficient]
    have he : ¬ ((w.1:ℕ)=(w'.1:ℕ) ∧ (w.2:ℕ)=(w'.2:ℕ)) := by
      intro hz
      exact hn (Prod.ext (Fin.ext hz.1.symm) (Fin.ext hz.2.symm))
    rw [ite_eq_right he,smul_zero]
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

def originalActualWNamedHZeroCoefficientBoxIso (h q : ℕ) :
    letI := originalActualWNamedHZeroModule K h q
    Γ(M K h q,⊤) ≃ₗ[K] coefficientBox K h q := by
  let _ := originalActualWNamedHZeroModule K h q
  exact LinearEquiv.ofBijective (originalActualWNamedHZeroCoefficientBoxMap K h q)
    ⟨original_actual_W_named_HZero_box_map_injective K h q,
      original_actual_W_named_HZero_box_map_surjective K h q⟩

theorem original_actual_W_named_HZero_exact_box_readback (h q : ℕ)
    (s : Γ(M K h q,⊤)) :
    (originalActualWNamedHZeroCoefficientBoxIso K h q s).val=R K h q s := rfl

theorem original_actual_W_named_HZero_finrank (h q : ℕ) :
    letI := originalActualWNamedHZeroModule K h q
    FiniteDimensional K Γ(M K h q,⊤) ∧ Module.finrank K Γ(M K h q,⊤)=(h+1)*(q+1) := by
  let _ := originalActualWNamedHZeroModule K h q
  exact ⟨(original_actual_W_named_HZero_nonnegative_bound K h q).1,
    (originalActualWNamedHZeroCoefficientBoxIso K h q).finrank_eq.trans (coefficientBox_finrank K h q)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
