import EPIPaperISexticOriginalAbsoluteNormalizationIsomorphism
import EPIPaperISexticOriginalDenseOpenBirational

/-! The original absolute normalization above the original A chart and
its established away localizations. No equivalence of cokernel modules is
asserted merely from these commutative scheme arrows. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem originalNormalization_inverse_over :
    (literalOriginalAbsoluteNormalizationIsoSource K).inv ≫
      literalOriginalAbsoluteNormalizationToQ K =
      literalSexticOriginalToQuotient K := by
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let F := literalSexticOriginalToQuotient K
  have h : e.hom ≫ F = n := literalOriginalAbsoluteNormalizationIsoSource_over K
  exact (congrArg (fun z => e.inv ≫ z) h.symm).trans
    ((Category.assoc e.inv e.hom F).symm.trans
      ((congrArg (fun z => z ≫ F) e.inv_hom_id).trans (Category.id_comp F)))

/-- The original affine source chart, transported along the actual
normalization isomorphism, not a new normalization scheme. -/
def literalOriginalNormalizationAChart :
    Spec (CommRingCat.of (SrcA K)) ⟶ literalOriginalAbsoluteNormalization K :=
  literalSourceChartInclusion K 0 ≫ (literalOriginalAbsoluteNormalizationIsoSource K).inv

theorem literalOriginalNormalizationAChart_over :
    literalOriginalNormalizationAChart K ≫ literalOriginalAbsoluteNormalizationToQ K =
      Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) ≫ originalY0SpecInclusion K := by
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let F := literalSexticOriginalToQuotient K
  let s := literalSourceChartInclusion K 0
  have hChart : s ≫ F =
      Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) ≫ originalY0SpecInclusion K :=
    (literalSexticOriginalToQuotient_chart K 0).trans (literalOriginalQ_A_chartArrow K)
  change (s ≫ e.inv) ≫ n = _
  exact (Category.assoc s e.inv n).trans
    ((congrArg (fun z => s ≫ z) (originalNormalization_inverse_over K)).trans hChart)

def literalOriginalNormalizationADistinguished (r : AffineImageRing K) :
    literalOriginalADenseOpenScheme K r ⟶ literalOriginalAbsoluteNormalization K :=
  literalOriginalADenseOpenToSource K r ≫ (literalOriginalAbsoluteNormalizationIsoSource K).inv

theorem literalOriginalNormalizationADistinguished_over (r : AffineImageRing K) :
    literalOriginalNormalizationADistinguished K r ≫ literalOriginalAbsoluteNormalizationToQ K =
      literalOriginalADenseOpenToQuotient K r := by
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let s := literalOriginalADenseOpenToSource K r
  change (s ≫ e.inv) ≫ n = _
  exact (Category.assoc s e.inv n).trans
    ((congrArg (fun z => s ≫ z) (originalNormalization_inverse_over K)).trans
      (literalOriginalADenseOpen_over K r))

theorem literalOriginalNormalizationADistinguished_isOpenImmersion (r : AffineImageRing K) :
    IsOpenImmersion (literalOriginalNormalizationADistinguished K r) := by
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  let s := literalOriginalADenseOpenToSource K r
  let _ : IsOpenImmersion s := literalOriginalADenseOpenToSource_isOpenImmersion K r
  change IsOpenImmersion (s ≫ e.inv)
  infer_instance

end EPIPaperISexticProj
