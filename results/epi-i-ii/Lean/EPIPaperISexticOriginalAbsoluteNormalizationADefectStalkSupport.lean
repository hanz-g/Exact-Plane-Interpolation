import EPIPaperISexticOriginalAbsoluteNormalizationADefectTildeModel

/-! At each actual A-chart point, precisely test the original global defect
on its genuine Scheme.Modules restriction stalk and exact affine support. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
open scoped OriginalANormalizationActions
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev originalNormalizationAStalkRing : CommRingCat.{u} :=
  CommRingCat.of (AffineImageRing K)

private abbrev originalNormalizationAStalkModule :
    ModuleCat.{u} (originalNormalizationAStalkRing K) :=
  ModuleCat.of (AffineImageRing K) (OriginalANormalizationCokernelR K)

private abbrev originalNormalizationATildePresheaf :
    TopCat.Presheaf AddCommGrpCat.{u} (Spec (originalNormalizationAStalkRing K)) :=
  (Scheme.Modules.toPresheaf (Spec (originalNormalizationAStalkRing K))).obj
    (AlgebraicGeometry.tilde.{u} (R := originalNormalizationAStalkRing K)
      (originalNormalizationAStalkModule K))

abbrev originalNormalizationDefectAdditivePresheaf :
    TopCat.Presheaf AddCommGrpCat.{u} (LiteralSexticQuotientProj K) :=
  (Scheme.Modules.toPresheaf (LiteralSexticQuotientProj K)).obj
    (literalOriginalAbsNormalizationDefect K)

set_option backward.isDefEq.respectTransparency false in
private def originalNormalizationADefect_stalkIso
    (p : Spec (originalNormalizationAStalkRing K)) :
    (originalNormalizationATildePresheaf K).stalk p ≅
      (originalNormalizationDefectAdditivePresheaf K).stalk (originalY0SpecInclusion K p) := by
  let A := Spec (originalNormalizationAStalkRing K)
  let j := originalY0SpecInclusion K
  let D := literalOriginalAbsNormalizationDefect K
  let T := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p
  let e := (Scheme.Modules.toPresheaf A).mapIso (originalNormalizationADefectTildeIso K)
  exact T.mapIso e ≪≫ (Scheme.Modules.restrictStalkNatIso j p).app D

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationADefect_stalkZero_iff (p : PrimeSpectrum (AffineImageRing K)) :
    IsZero ((originalNormalizationDefectAdditivePresheaf K).stalk
      (originalY0SpecInclusion K p)) ↔ p ∉ Set.range (imagePoint K) := by
  let e := originalNormalizationADefect_stalkIso K p
  have hs : IsZero ((originalNormalizationATildePresheaf K).stalk p) ↔
      p ∉ Module.support (AffineImageRing K) (OriginalANormalizationCokernelR K) :=
    EPI.AffineTildeCokernelSupport.tilde_additiveStalk_isZero_iff
      (R := originalNormalizationAStalkRing K) (originalNormalizationAStalkModule K) p
  rw [originalANormalizationSupport K] at hs
  exact ⟨fun hz => hs.mp (hz.of_iso e), fun hz => (hs.mpr hz).of_iso e.symm⟩

end EPIPaperISexticProj
