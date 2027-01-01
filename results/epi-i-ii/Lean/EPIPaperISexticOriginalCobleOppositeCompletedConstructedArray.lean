import EPIPaperISexticOriginalCobleOppositeCompletedExpansion
import EPICobleOppositeEigenCoordinateArray

/-! Complete local coefficient construction for the original (13.5)
at the genuine branch completion. No supplied existence of an
eigen-expansion remains in the conclusion. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPI.CobleOppositeRuling EPI.CobleFractionalOrderTransfer
open EPI.CobleOppositeActualFormalSquareRoot MvPolynomial
open scoped BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCompletedBinaryForm (i : ActualE0BranchIndex) (h : ℕ)
    (F : BinaryForm (RatFunc K) h) : BinaryForm (CobleCompletedZFrac K) h :=
  ⟨MvPolynomial.map (originalCobleOppositeCompletedRatMap K i) F.val,
    (show F.val.IsHomogeneous h from F.property).map (originalCobleOppositeCompletedRatMap K i)⟩

def originalCompletedEigenArray (i : ActualE0BranchIndex) (h : ℕ) (F : BinaryForm (RatFunc K) h) :
    Fin (h+1) → CobleCompletedZFrac K :=
  oppositeEigenCoordinateCoefficients h (cobleCompletionInto K (completedOppositeRoot K i))
    (originalCompletedBinaryForm K i h F)

theorem originalCompletedEigenArray_expand
    (i : ActualE0BranchIndex) (h : ℕ) (F : BinaryForm (RatFunc K) h) :
    MvPolynomial.map (originalCobleOppositeCompletedRatMap K i) F.val =
      ∑ j : Fin (h+1), C (originalCompletedEigenArray K i h F j) *
        (completedOppositeFormMinus K i)^j.val * (completedOppositeFormPlus K i)^(h-j.val) := by
  let ψ := completedOppositeRoot K i
  let f := cobleCompletionInto K
  have hf : Function.Injective f := IsFractionRing.injective (PowerSeries K) (CobleCompletedZFrac K)
  have hp : ψ ≠ 0 := by
    intro he
    apply EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
    exact (formalRoot_constant _).symm.trans
      ((congrArg PowerSeries.constantCoeff he).trans (map_zero _))
  have hψ : f ψ ≠ 0 := fun he => hp (hf (he.trans (map_zero f).symm))
  let j : K →+* CobleCompletedZFrac K := f.comp PowerSeries.C
  have hj : Function.Injective j := hf.comp PowerSeries.C_injective
  have h₂ : (2 : CobleCompletedZFrac K) ≠ 0 := by
    intro he
    apply (two_ne_zero : (2:K) ≠ 0)
    apply hj
    exact (map_ofNat j 2).trans (he.trans (map_zero j).symm)
  exact binaryForm_eq_its_oppositeEigenCoordinateArray h (f ψ) h₂ hψ
    (originalCompletedBinaryForm K i h F)

theorem original_opposite_completed_coefficients_and_weight_exchange
    (i : ActualE0BranchIndex) (h t : ℕ) (u₀ : ℤ) (ht : (t : ℤ) = 2*(h : ℤ)-u₀)
    (F : BinaryForm (RatFunc K) h) :
    let d := originalCompletedEigenArray K i h F
    let b := fun j : Fin (h+1) => originalCompletedEigenCoefficient K i h u₀ (d j) j
    (MvPolynomial.map (originalCobleOppositeCompletedRatMap K i)
      (originalCobleOppositeFractionTransform K h u₀ F).val =
      ∑ j : Fin (h+1), C (b j) * (completedOppositeFormMinus K i)^j.val *
        (completedOppositeFormPlus K i)^(h-j.val)) ∧
    ((∀ j : Fin (h+1), FractionalAtLeast (cobleCompletionInto K) PowerSeries.X
      ((t : ℤ)-2*(j.val : ℤ)).toNat (b j)) ↔
     (∀ j : Fin (h+1), FractionalAtLeast (cobleCompletionInto K) PowerSeries.X
      (u₀-2*((h : ℤ)-(j.val : ℤ))).toNat (d j))) :=
  ⟨original_completed_opposite_expansion_read K i h u₀ F (originalCompletedEigenArray K i h F)
      (originalCompletedEigenArray_expand K i h F),
    original_completed_opposite_expansion_order_iff K i h t u₀ ht (originalCompletedEigenArray K i h F)⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
