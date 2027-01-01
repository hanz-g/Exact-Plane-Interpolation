import EPIPaperISexticOriginalCobleOldIndividualExceptionalCutIdeal

/-! The genuine old Γ∪E_i is the schematic union of the original strict
transform with the original, exactly labelled whole exceptional fibre.
This is not the first/second-family central fibre union. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open Scheme.IdealSheafData TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Y := OriginalCobleGluedOldArm K
private abbrev G := originalCobleStrictTransformIdeal K
private abbrev E (i : Fin 10) := originalCobleOldIndividualExceptionalIdeal K i
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (originalCobleGluedOldProjection K) (μ K i)

abbrev originalCobleOldGammaExceptionalUnionIdeal (i : Fin 10) : (Y K).IdealSheafData :=
  G K ⊓ E K i
abbrev originalCobleOldGammaExceptionalUnion (i : Fin 10) :=
  (originalCobleOldGammaExceptionalUnionIdeal K i).subscheme
abbrev originalCobleOldGammaExceptionalUnionInclusion (i : Fin 10) :
    originalCobleOldGammaExceptionalUnion K i ⟶ Y K :=
  (originalCobleOldGammaExceptionalUnionIdeal K i).subschemeι
abbrev originalCobleOldGammaToExceptionalUnion (i : Fin 10) :
    OriginalCobleActualStrictTransform K ⟶ originalCobleOldGammaExceptionalUnion K i :=
  inclusion (inf_le_left : G K ⊓ E K i ≤ G K)
abbrev originalCobleOldExceptionalToGammaUnion (i : Fin 10) :
    OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i) ⟶
      originalCobleOldGammaExceptionalUnion K i :=
  (p K i).toImage ≫ inclusion (inf_le_right : G K ⊓ E K i ≤ E K i)

theorem original_coble_old_Gamma_and_labelled_Ei_inclusions_over_Y (i : Fin 10) :
    originalCobleOldGammaToExceptionalUnion K i ≫ originalCobleOldGammaExceptionalUnionInclusion K i =
      originalCobleActualStrictTransformInclusion K ∧
    originalCobleOldExceptionalToGammaUnion K i ≫ originalCobleOldGammaExceptionalUnionInclusion K i =
      p K i := by
  refine ⟨inclusion_subschemeι _,?_⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => (p K i).toImage ≫ f) (inclusion_subschemeι _)).trans
      (Scheme.Hom.toImage_imageι (p K i)))

theorem original_coble_old_Gamma_and_labelled_Ei_union_range (i : Fin 10) :
    Set.range (originalCobleOldGammaExceptionalUnionInclusion K i) =
      Set.range (originalCobleActualStrictTransformInclusion K) ∪ Set.range (p K i) := by
  let _ : IsClosedImmersion (μ K i) := by
    change IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i) ≫
      literalSexticOriginalQuotientToPlane K)
    let _ : IsClosedImmersion (originalY0MarkedFieldPoint K (originalCobleFinTenOrder i)) :=
      originalY0MarkedFieldPoint_isClosedImmersion K (originalCobleFinTenOrder i)
    let _ : IsClosedImmersion (literalSexticOriginalQuotientToPlane K) :=
      literalSexticOriginalQuotientToPlane_isClosedImmersion K
    infer_instance
  let _ : IsClosedImmersion (p K i) := inferInstanceAs
    (IsClosedImmersion (pullback.fst (originalCobleGluedOldProjection K) (μ K i)))
  have hP : (G K)*(E K i) ≤ G K ⊓ E K i := by
    intro U
    exact Ideal.mul_le_inf
  have hS : (G K ⊓ E K i).support = (G K).support ⊔ (E K i).support := by
    apply le_antisymm
    · exact (support_antitone hP).trans_eq (support_mul _ _)
    · exact sup_le (support_antitone inf_le_left) (support_antitone inf_le_right)
  have he : ((E K i).support : Set (Y K)) = Set.range (p K i) :=
    (Scheme.Hom.support_ker (p K i)).trans (p K i).isClosedEmbedding.isClosed_range.closure_eq
  change Set.range (G K ⊓ E K i).subschemeι =
    Set.range (G K).subschemeι ∪ Set.range (p K i)
  rw [range_subschemeι,range_subschemeι,hS,Closeds.coe_sup,he]

end EPIPaperISexticProj.E0AlgebraicSpecialization
