import EPIPaperISexticOriginalCobleOppositeActualWeightedSpaceLinear
import EPIPaperICobleWeightedPolynomialGraphRank

/-! Specialize the original reciprocal weighted-space injection to
the SAME twenty roots and the exact opposite root list. The result
is a numerical graph-row capacity upper bound, without claiming
maximal rank of additional pair conditions. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPI.CobleWeightedPolynomialSubspace
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

theorem original_Coble_opposite_constraint_finrank_le_row_capacity
    (h p : ℕ) (u₀ : ℤ) :
    Module.finrank K (OriginalCobleOppositeWeightedPolynomialSpace K h p u₀) ≤
      ∑ j : Fin (p+1), (h+2*(p-j.val)+1-20*((u₀-2*(j.val : ℤ)).toNat)) := by
  have hinj : Function.Injective (fun i : ActualE0BranchIndex => -originalCobleEulerAllBranchParameter K i) := by
    intro i j he
    have h' : originalCobleEulerAllBranchParameter K i=originalCobleEulerAllBranchParameter K j := neg_inj.mp he
    exact twenty_squares K (congrArg (fun x : K => x^2) h')
  let A : ULift.{u} ActualE0BranchIndex → K := fun i => -originalCobleEulerAllBranchParameter K i.down
  have hA : Function.Injective A := by
    intro i j he
    have h : i.down = j.down := hinj he
    exact ULift.ext h
  have hcard : Fintype.card (ULift.{u} ActualE0BranchIndex)=20 := by
    rw [Fintype.card_ulift]
    decide
  have hSub : weightedPolynomialSubspace K A h p u₀.toNat =
      weightedPolynomialSubspace K (fun i : ActualE0BranchIndex => -originalCobleEulerAllBranchParameter K i)
        h p u₀.toNat := by
    apply Submodule.ext
    intro f
    constructor
    · intro hf
      exact ⟨hf.1,fun i => hf.2 (ULift.up i)⟩
    · intro hf
      exact ⟨hf.1,fun i => hf.2 i.down⟩
  have hRank := weightedPolynomialSubspace_finrank_le_graph_row_capacity K A hA h p u₀.toNat
  rw [hSub] at hRank
  have he (j : Fin (p+1)) : (u₀-2*(j.val : ℤ)).toNat = u₀.toNat-2*j.val := by omega
  simpa only [graphRowQuotientDimension,hcard,he] using hRank

theorem original_Coble_old_constraint_finrank_le_opposite_graph_row_capacity
    (h q p t : ℕ) (u₀ : ℤ) (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=q+20*h) :
    Module.finrank K (OriginalCobleOldWeightedPolynomialSpace K h q t) ≤
      ∑ j : Fin (p+1), (h+2*(p-j.val)+1-20*((u₀-2*(j.val : ℤ)).toNat)) :=
  (original_Coble_old_weighted_finrank_le_opposite_weighted_finrank K h q p t u₀ ht hN).trans
    (original_Coble_opposite_constraint_finrank_le_row_capacity K h p u₀)

end EPIPaperISexticProj.E0AlgebraicSpecialization
