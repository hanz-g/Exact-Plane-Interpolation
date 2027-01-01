import EPIPaperISexticOriginalCobleOldExceptionalProductSeparatorSpec
import EPIPaperISexticOriginalCobleOldIndividualExceptionalOtherCut
import EPIActualAffineOpenIdealEqualityFromSpec

/-! The actual divisor Γ+2E_i has local equation e_i²g on either original
cut above i, and g on every foreign selected cut. All ideals refer to
the same old glued surface; E_i is its true labelled closed fibre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.ActualPlaneChartZero
open EPIOneMarkedRees EPI.CobleReesSeparatorCut Scheme.IdealSheafData
open EPI.ActualAffineOpenIdealEqualityFromSpec
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev J := originalCobleOldExceptionalIdeal K
private abbrev D := originalCobleStrictTransformIdeal K
private abbrev E (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i
private abbrev V (t : actualReesIndex (I K)) (s : Poly₂ K) := originalCobleOldSeparatorAffineOpen K t s

abbrev originalCobleOldGammaTwiceExceptionalIdeal (i : Fin 10) : (Y K).IdealSheafData :=
  D K * E K i ^ 2

private theorem old_separator_ideal_eq_from_Spec
    (t : actualReesIndex (I K)) (s : Poly₂ K) (A B : (Y K).IdealSheafData)
    (h : let f := originalCobleOldActualSeparatorLeftArrow K t s ≫ originalCobleOldLeftEmbedding K
      A.comap f = B.comap f) :
    A.ideal (V K t s) = B.ideal (V K t s) := by
  let f := originalCobleOldActualSeparatorLeftArrow K t s
  let j := originalCobleOldLeftEmbedding K
  let _ : IsOpenImmersion f := originalCobleOldActualSeparatorLeftArrow_openImmersion K t s
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  exact actual_affine_open_ideal_eq_of_comap_eq (f ≫ j) (V K t s)
    (originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K t s) A B h

theorem original_coble_old_individual_exceptional_ideal_eq_J_on_own_cut
    (i : Fin 10) (b : Fin 2) (s : Poly₂ K) (t : Fin 2 → actualReesIndex (I K))
    (hs : s ≠ 0) (ht : ∀ j, (t j).val = s * markedGenerator (originalCobleAffineOrderedMark K i) j)
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (markedIdeal (originalCobleAffineOrderedMark K i)).map
        (algebraMap (Poly₂ K) (Localization.Away s)))
    (hKeep : IsCoprime (markedIdeal (originalCobleAffineOrderedMark K i)) (Ideal.span (Set.singleton s))) :
    (E K i).ideal (V K (t b) s) = (J K).ideal (V K (t b) s) :=
  old_separator_ideal_eq_from_Spec K (t b) s (E K i) (J K)
    ((original_coble_individual_exceptional_ideal_on_same_selected_cut K i b s t hs ht hI hKeep).trans
      (original_coble_old_exceptional_product_on_same_separator_Spec K (t b) s).symm)

theorem original_coble_old_Gamma_twice_exceptional_eq_same_product_on_own_cut
    (i : Fin 10) (b : Fin 2) (s : Poly₂ K) (t : Fin 2 → actualReesIndex (I K))
    (hs : s ≠ 0) (ht : ∀ j, (t j).val = s * markedGenerator (originalCobleAffineOrderedMark K i) j)
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (markedIdeal (originalCobleAffineOrderedMark K i)).map
        (algebraMap (Poly₂ K) (Localization.Away s)))
    (hKeep : IsCoprime (markedIdeal (originalCobleAffineOrderedMark K i)) (Ideal.span (Set.singleton s))) :
    (originalCobleOldGammaTwiceExceptionalIdeal K i).ideal (V K (t b) s) =
      ((J K)^2 * D K).ideal (V K (t b) s) := by
  let U := V K (t b) s
  change (D K).ideal U * (E K i).ideal U ^ 2 = (J K).ideal U ^ 2 * (D K).ideal U
  rw [original_coble_old_individual_exceptional_ideal_eq_J_on_own_cut K i b s t hs ht hI hKeep,mul_comm]

theorem original_coble_old_Gamma_twice_exceptional_eq_Gamma_on_other_cut
    (i : Fin 10) (t : actualReesIndex (I K)) (s : Poly₂ K)
    (hs : s ∈ markedIdeal (originalCobleAffineOrderedMark K i)) :
    (originalCobleOldGammaTwiceExceptionalIdeal K i).ideal (V K t s) =
      (D K).ideal (V K t s) := by
  let W := V K t s
  have he : (E K i).ideal W = (⊤ : (Y K).IdealSheafData).ideal W :=
    old_separator_ideal_eq_from_Spec K t s (E K i) ⊤
      ((original_coble_individual_exceptional_ideal_unit_on_other_cut K i t s hs).trans (by simp))
  change (D K).ideal W * (E K i).ideal W ^ 2 = (D K).ideal W
  have he' : (E K i).ideal W = (⊤ : Ideal Γ(Y K,W.val)) := he
  have hPow : ((⊤ : Ideal Γ(Y K,W.val)) ^ 2) = ⊤ := Ideal.top_pow (Γ(Y K,W.val)) 2
  exact (congrArg (fun A : Ideal Γ(Y K,W.val) => (D K).ideal W * A^2) he').trans
    ((congrArg (fun A : Ideal Γ(Y K,W.val) => (D K).ideal W * A) hPow).trans
      (Ideal.mul_top ((D K).ideal W)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
