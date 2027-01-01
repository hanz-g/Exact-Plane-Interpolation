import EPIPaperISexticOriginalSourceGlobalLaurent
import EPIPaperISexticOriginalSourceCoefficientGlobal

/-! Actual degree-zero global sections of the original Q and of its
canonical normalization: the original pullback, not an abstract scalar
identification, is bijective. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite HomogeneousLocalization
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjCoefficientSections_surjective :
    Function.Surjective (originalBinaryProjCoefficientSections K) := by
  let e := Scheme.ΓSpecIso (CommRingCat.of (Std K (Fin 2) (0 : Fin 2)))
  let j := literalOriginalSourceStandardInclusion K 0
  intro s
  obtain ⟨a, ha⟩ := originalSourceGlobalChartX_constant K s
  refine ⟨a, ?_⟩
  apply originalBinaryProjSourceChartX_appTop_injective K
  apply e.commRingCatIsoToRingEquiv.injective
  have h : e.hom (j.appTop (originalBinaryProjCoefficientSections K a)) =
      algebraMap K (Std K (Fin 2) 0) a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (originalBinaryProjCoefficientSections_readX K)) a
  exact h.trans ha.symm

theorem originalSexticParameterizationAppTop_surjective :
    Function.Surjective (literalSexticOriginalToQuotient K).appTop := by
  intro s
  obtain ⟨a, ha⟩ := originalBinaryProjCoefficientSections_surjective K s
  let r := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (originalY0CoefficientStructure K).appTop
  refine ⟨r a, ?_⟩
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (originalBinaryProjCoefficientSections_fromQ K)) a).trans ha

theorem originalNormalizationAppTop_bijective [CharZero K] :
    Function.Bijective (literalOriginalAbsoluteNormalizationToQ K).appTop :=
  ⟨literalOriginalAbsNormalizationApp_injective K ⊤,
    (originalNormalizationSourceGlobal_surjective_iff K).mpr
      (originalSexticParameterizationAppTop_surjective K)⟩

end EPIPaperISexticProj
