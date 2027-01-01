import EPIPaperISexticOriginalCobleManuscriptPolynomialLinear
import EPIPaperISexticOriginalCobleOppositeInversePolynomialLinearMap
import EPIPaperICobleWeightedGraphRowQuotientLinear

/-! The original opposite weighted polynomial is encoded linearly by
exactly the printed (13.2) coefficient columns, including signed u.
The linear expansion of the encoded columns recovers the same
polynomial, so the subsequent matrix rank cannot count a wrong model. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj Polynomial
open EPIPaperI.CobleWBranchSeries EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
noncomputable section
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev a (i : ActualE0BranchIndex) := -originalCobleEulerAllBranchParameter K i
private abbrev Opp (h p : ℕ) (u₀ : ℤ) := OriginalCobleOppositeWeightedPolynomialSpace K h p u₀
private abbrev CIndex (h p w : ℕ) := OriginalGraphColumnIndex h p w

private theorem oppositeManuscriptParameters_injective : Function.Injective (a K) := by
  intro i j he
  have h' : originalCobleEulerAllBranchParameter K i = originalCobleEulerAllBranchParameter K j :=
    neg_inj.mp he
  exact twenty_squares K (congrArg (fun x : K => x^2) h')

private abbrev U (h p : ℕ) (u₀ : ℤ) (j : Fin (p+1)) :=
  weightedGraphRowQuotientLinear K (a K) (oppositeManuscriptParameters_injective K) h p u₀.toNat j

def originalCobleManuscriptColumnsLinear (h p w : ℕ) (u₀ : ℤ) :
    Opp K h p u₀ →ₗ[K] (CIndex h p w → K) :=
  LinearMap.pi fun j =>
    (Polynomial.lcoeff K j.2.val).comp
      ((Polynomial.degreeLT K (graphRowQuotientDimension h p u₀.toNat
        (Fintype.card ActualE0BranchIndex) j.1)).subtype.comp (U K h p u₀ j.1))

theorem original_Coble_manuscript_U_recovers_actual_row_quotient
    (h p w : ℕ) (u₀ : ℤ) (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (G : Opp K h p u₀) (j : Fin (p+1)) :
    (originalCobleManuscriptU K h p w (originalCobleManuscriptColumnsLinear K h p w u₀ G) j).val =
      (U K h p u₀ j G).val := by
  have hCard : Fintype.card ActualE0BranchIndex=20 := by decide
  have hD : graphRowQuotientDimension h p u₀.toNat (Fintype.card ActualE0BranchIndex) j =
      originalGraphColumnCount h p w j :=
    (congrArg (fun n => graphRowQuotientDimension h p u₀.toNat n j) hCard).trans
      (original_graph_column_count_exact h p w u₀ hNum j)
  let u' : Polynomial.degreeLT K (originalGraphColumnCount h p w j) :=
    ⟨(U K h p u₀ j G).val,(congrArg (fun n => (U K h p u₀ j G).val ∈ Polynomial.degreeLT K n) hD).mp
      (U K h p u₀ j G).property⟩
  have h : originalCobleManuscriptU K h p w (originalCobleManuscriptColumnsLinear K h p w u₀ G) j = u' := by
    apply (Polynomial.degreeLTEquiv K (originalGraphColumnCount h p w j)).injective
    funext k
    change (originalCobleManuscriptU K h p w
      (originalCobleManuscriptColumnsLinear K h p w u₀ G) j).val.coeff k.val =
        (U K h p u₀ j G).val.coeff k.val
    exact original_Coble_manuscript_U_coeff K h p w
      (originalCobleManuscriptColumnsLinear K h p w u₀ G) j k
  exact congrArg Subtype.val h

theorem original_Coble_manuscript_columns_reconstruct
    (h p w : ℕ) (u₀ : ℤ) (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (G : Opp K h p u₀) :
    originalCobleManuscriptPolynomialLinear K h p w u₀
      (originalCobleManuscriptColumnsLinear K h p w u₀ G) = G.val := by
  have hP := (mem_coefficientBox_iff_degree_bounds K h p G.val).mp G.property.1
  rw [original_Coble_manuscript_polynomial_readback]
  calc
    _ = originalGraphExpandedPolynomial K p (originalCanonicalGraphRows K p G.val) := by
      unfold originalGraphExpandedPolynomial
      apply Finset.sum_congr rfl
      intro j _
      have he : (u₀-2*(j.val : ℤ)).toNat = u₀.toNat-2*j.val := by omega
      rw [original_Coble_manuscript_U_recovers_actual_row_quotient K h p w u₀ hNum G j,
        he,weightedGraphRowQuotientLinear_readback K (a K) (oppositeManuscriptParameters_injective K)
          h p u₀.toNat j G]
      exact congrArg (fun R : K[X] => Polynomial.C (R^(u₀.toNat-2*j.val)*(U K h p u₀ j G).val)*
          (Z K-(Y K)^2)^j.val)
        (original_Coble_opposite_marked_product K).symm
    _ = G.val := original_graph_canonical_rows_reconstruct K p G.val hP.1

theorem original_Coble_manuscript_columns_injective
    (h p w : ℕ) (u₀ : ℤ) (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ)) :
    Function.Injective (originalCobleManuscriptColumnsLinear K h p w u₀) := by
  intro G H hcol
  apply Subtype.ext
  have he := congrArg (originalCobleManuscriptPolynomialLinear K h p w u₀) hcol
  rwa [original_Coble_manuscript_columns_reconstruct K h p w u₀ hNum G,
    original_Coble_manuscript_columns_reconstruct K h p w u₀ hNum H] at he

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
