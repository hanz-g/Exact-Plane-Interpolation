import EPIPaperISexticOriginalGlobalChartGlue
import EPIPaperISexticOriginalQuotientPlaneClosed
import EPIPaperISexticOriginalAChartGenericComparison
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! The original quotient Proj is the canonical scheme-theoretic image
of the original plane map. The comparison is over the actual plane and
identifies the original source factor. No degree, genus or nodality. -/
noncomputable section

namespace EPIPaperISexticProj
open AlgebraicGeometry CategoryTheory TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

theorem literalSexticOriginalToQuotient_hitsGeneric :
    literalSexticOriginalToQuotient K
      (literalSourceChartInclusion K 0 (literalOriginalSourceAZero K)) =
        genericPoint (LiteralSexticQuotientProj K) := by
  change (literalSourceChartInclusion K 0 ≫ literalSexticOriginalToQuotient K)
    (literalOriginalSourceAZero K) = _
  rw [literalSexticOriginalToQuotient_chart]
  exact literalOriginalQ_A_chart_sendsZeroToGeneric K

theorem literalSexticOriginalToQuotient_dominant :
    IsDominant (literalSexticOriginalToQuotient K) := by
  constructor
  rw [DenseRange, dense_iff_closure_eq]
  have hm : ({genericPoint (LiteralSexticQuotientProj K)} :
      Set (LiteralSexticQuotientProj K)) ⊆ Set.range (literalSexticOriginalToQuotient K) := by
    intro p hp
    have hp' := Set.mem_singleton_iff.mp hp
    subst p
    exact ⟨literalSourceChartInclusion K 0 (literalOriginalSourceAZero K),
      literalSexticOriginalToQuotient_hitsGeneric K⟩
  have he : closure ({genericPoint (LiteralSexticQuotientProj K)} :
      Set (LiteralSexticQuotientProj K)) = Set.univ :=
    isGenericPoint_def.mp (genericPoint_spec (LiteralSexticQuotientProj K))
  exact Set.Subset.antisymm (Set.subset_univ _) (he ▸ closure_mono hm)

theorem literalSexticOriginalToQuotient_kernel :
    (literalSexticOriginalToQuotient K).ker = ⊥ := by
  let _ : IsDominant (literalSexticOriginalToQuotient K) :=
    literalSexticOriginalToQuotient_dominant K
  let _ : IsSchemeTheoreticallyDominant (literalSexticOriginalToQuotient K) :=
    IsSchemeTheoreticallyDominant.of_isDominant (literalSexticOriginalToQuotient K)
  exact (literalSexticOriginalToQuotient K).ker_eq_bot

theorem literalSexticOriginalToPlane_kernel :
    (literalSexticOriginalToPlane K).ker = (literalSexticOriginalQuotientToPlane K).ker := by
  change (literalSexticOriginalToQuotient K ≫ literalSexticOriginalQuotientToPlane K).ker =
    (literalSexticOriginalQuotientToPlane K).ker
  rw [Scheme.Hom.ker_comp, literalSexticOriginalToQuotient_kernel, Scheme.IdealSheafData.map_bot]

private theorem imageEqToIso_hom_ι {Y : Scheme.{u}} {I J : Y.IdealSheafData} (h : I = J) :
    (eqToIso (congrArg (fun L : Y.IdealSheafData => L.subscheme) h)).hom ≫ J.subschemeι =
      I.subschemeι := by
  subst J
  simp

def literalSexticOriginalSchematicImageIso :
    LiteralSexticQuotientProj K ≅ (literalSexticOriginalToPlane K).image := by
  let _ : IsClosedImmersion (literalSexticOriginalQuotientToPlane K) :=
    literalSexticOriginalQuotientToPlane_isClosedImmersion K
  exact asIso (literalSexticOriginalQuotientToPlane K).toImage ≪≫
    eqToIso (congrArg (fun L : (Proj (planeGrade K)).IdealSheafData => L.subscheme)
      (literalSexticOriginalToPlane_kernel K).symm)

theorem literalSexticOriginalSchematicImageIso_overPlane :
    (literalSexticOriginalSchematicImageIso K).hom ≫ (literalSexticOriginalToPlane K).imageι =
      literalSexticOriginalQuotientToPlane K := by
  change ((literalSexticOriginalQuotientToPlane K).toImage ≫
    (eqToIso (congrArg (fun L : (Proj (planeGrade K)).IdealSheafData => L.subscheme)
      (literalSexticOriginalToPlane_kernel K).symm)).hom) ≫ _ = _
  rw [Category.assoc,
    imageEqToIso_hom_ι (literalSexticOriginalToPlane_kernel K).symm,
    Scheme.Hom.toImage_imageι]

theorem literalSexticOriginalSchematicImageIso_source :
    literalSexticOriginalToQuotient K ≫ (literalSexticOriginalSchematicImageIso K).hom =
      (literalSexticOriginalToPlane K).toImage := by
  apply (cancel_mono (literalSexticOriginalToPlane K).imageι).mp
  calc
    _ = literalSexticOriginalToQuotient K ≫ ((literalSexticOriginalSchematicImageIso K).hom ≫
        (literalSexticOriginalToPlane K).imageι) := Category.assoc _ _ _
    _ = literalSexticOriginalToQuotient K ≫ literalSexticOriginalQuotientToPlane K :=
      congrArg (fun a => literalSexticOriginalToQuotient K ≫ a)
        (literalSexticOriginalSchematicImageIso_overPlane K)
    _ = literalSexticOriginalToPlane K := rfl
    _ = _ := (Scheme.Hom.toImage_imageι (literalSexticOriginalToPlane K)).symm

end EPIPaperISexticProj
