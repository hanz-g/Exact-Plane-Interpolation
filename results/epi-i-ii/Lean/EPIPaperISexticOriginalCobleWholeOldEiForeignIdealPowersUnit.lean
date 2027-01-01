import EPIPaperISexticOriginalCobleOldIndividualExceptionalOtherCut
import EPIPaperISexticOriginalCobleOldExceptionalFibreActualTwoCuts
import EPIActualAffineOpenIdealEqualityFromSpec

/-! The same actual chosen separator at an old labelled Ei point
trivializes all FOREIGN labelled ideals and all their powers. No
change of marking or base field. This is stronger than checking
unit on the reduced intersection: the original ideals are unit on
one actual ambient neighbourhood. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIOneMarkedRees EPI.CobleReesSeparatorCut Scheme.IdealSheafData
open EPI.ActualAffineOpenIdealEqualityFromSpec
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (π K) (μ K i)
private abbrev D (l : Fin 10) := originalCobleOldIndividualExceptionalIdeal K l

theorem original_coble_whole_old_Ei_foreign_powers_unit_on_same_selected_neighbourhood
    (i : Fin 10) (x : E K i) :
    ∃ U : (Y K).affineOpens, p K i x ∈ U.val ∧
      ∀ l : Fin 10, l ≠ i → ∀ n : ℕ, ((D K l)^n).ideal U = ⊤ := by
  let e := originalCobleOldExceptionalLeftFibreIso K i
  let y := e.inv x
  let f : OriginalCobleOldExceptionalLeftFibre K i ⟶ Y K :=
    pullback.fst (actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K))
      (originalCobleOldMarkedAffineFieldPoint K i) ≫ originalCobleOldLeftEmbedding K
  obtain ⟨s,t,hs,hKeep,hEx,hI,ht,hCover⟩ :=
    originalCobleOldExceptionalLeftFibre_covered_by_its_two_separator_charts K i
  have hy : y ∈ ⨆ j : Fin 2, f ⁻¹ᵁ (originalCobleOldSeparatorAffineOpen K (t j) s).val :=
    hCover.ge (Opens.mem_top y)
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp hy
  let U := originalCobleOldSeparatorAffineOpen K (t b) s
  have hOver : e.hom ≫ p K i = f := (originalCobleOldExceptionalLeftFibreIso_over_both K i).1
  have hEval : e.hom (e.inv x) = x :=
    (Scheme.Hom.comp_apply e.inv e.hom x).symm.trans
      (congrArg (fun q : E K i ⟶ E K i => q x) e.inv_hom_id)
  have hyx : f y = p K i x :=
    (congrArg (fun q : OriginalCobleOldExceptionalLeftFibre K i ⟶ Y K => q y) hOver).symm.trans
      (congrArg (p K i) hEval)
  have hxU : p K i x ∈ U.val := hyx ▸ (show f y ∈ U.val from hb)
  let a := originalCobleOldActualSeparatorLeftArrow K (t b) s
  let j := originalCobleOldLeftEmbedding K
  let _ : IsOpenImmersion a := originalCobleOldActualSeparatorLeftArrow_openImmersion K (t b) s
  let _ : IsOpenImmersion j := originalCobleOldLeftEmbedding_isOpenImmersion K
  refine ⟨U,hxU,?_⟩
  intro l hl n
  have hUnit : (D K l).ideal U = (⊤ : (Y K).IdealSheafData).ideal U :=
    actual_affine_open_ideal_eq_of_comap_eq (a ≫ j) U
      (originalCobleOldActualSeparatorLeftArrow_range_on_glued_old K (t b) s) (D K l) ⊤
      ((original_coble_individual_exceptional_ideal_unit_on_other_cut K l (t b) s (hEx l hl)).trans (by simp))
  have hU : (D K l).ideal U = (⊤ : Ideal Γ(Y K,U.val)) := hUnit
  change (D K l).ideal U ^ n = ⊤
  exact (congrArg (fun A : Ideal Γ(Y K,U.val) => A^n) hU).trans (Ideal.top_pow (Γ(Y K,U.val)) n)

end EPIPaperISexticProj.E0AlgebraicSpecialization
