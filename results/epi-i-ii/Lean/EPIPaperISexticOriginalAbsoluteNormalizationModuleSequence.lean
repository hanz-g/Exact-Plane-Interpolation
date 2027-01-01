import EPIPaperISexticOriginalAbsoluteNormalizationGlobalDefect
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The exact original normalization arrow of O_Q-modules is monic.
The actual global defect is its cokernel; obtain the true short exact
sequence without deducing any sheaf cohomology yet. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj

attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

set_option backward.isDefEq.respectTransparency false in
theorem literalOriginalAbsNormalizationApp_injective
    (W : (LiteralSexticQuotientProj K).Opens) :
    Function.Injective ((literalOriginalAbsoluteNormalizationToQ K).app W) := by
  let X := LiteralSexticQuotientProj K
  let n := literalOriginalAbsoluteNormalizationToQ K
  let F : TopCat.Sheaf CommRingCat.{u} X := X.sheaf
  intro x y h
  refine TopCat.Presheaf.section_ext (C := CommRingCat.{u}) F W x y ?_
  intro p hp
  apply originalAbsoluteNormalization_pushforwardStalkMap_injective K p
  let j := (literalOriginalAbsNormalizationPushforward K).germ W p hp
  have hh := literalOriginalAbsNormalizationPushforwardStalkMap_germ K W p hp
  have hx : literalOriginalAbsNormalizationPushforwardStalkMap K p
      (X.presheaf.germ W p hp x) = j (n.app W x) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) x
  have hy : literalOriginalAbsNormalizationPushforwardStalkMap K p
      (X.presheaf.germ W p hp y) = j (n.app W y) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) y
  exact hx.trans ((congrArg (fun a => j a) h).trans hy.symm)

set_option backward.isDefEq.respectTransparency false in
theorem literalOriginalAbsNormalizationModuleArrow_mono :
    Mono (literalOriginalAbsNormalizationModuleArrow K) := by
  constructor
  intro Z f g h
  apply Scheme.Modules.hom_ext
  intro W
  apply AddCommGrpCat.ext
  intro x
  change (f.val.app (op W)).hom x = (g.val.app (op W)).hom x
  have hx := congrArg
    (fun a : Z ⟶ literalOriginalAbsNormalizedModulePushforward K =>
      (a.val.app (op W)).hom x) h
  change ((literalOriginalAbsNormalizationModuleArrow K).val.app (op W)).hom
      ((f.val.app (op W)).hom x) =
    ((literalOriginalAbsNormalizationModuleArrow K).val.app (op W)).hom
      ((g.val.app (op W)).hom x) at hx
  have hf := literalOriginalAbsNormalizationModuleArrow_app K W ((f.val.app (op W)).hom x)
  have hg := literalOriginalAbsNormalizationModuleArrow_app K W ((g.val.app (op W)).hom x)
  exact literalOriginalAbsNormalizationApp_injective K W (hf.symm.trans (hx.trans hg))

/-- Real O_Q short complex, with rightmost object the original D. -/
def originalNormalizationModuleSequence : ShortComplex (LiteralSexticQuotientProj K).Modules :=
  ShortComplex.cokernelSequence (literalOriginalAbsNormalizationModuleArrow K)

theorem originalNormalizationModuleSequence_shortExact :
    (originalNormalizationModuleSequence K).ShortExact := by
  let a := literalOriginalAbsNormalizationModuleArrow K
  exact ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact a)
    (literalOriginalAbsNormalizationModuleArrow_mono K)
    (inferInstance : Epi (ShortComplex.cokernelSequence a).g)

/-- The actual canonical normalization is finite over the same original
Q, by the verified over-Q comparison with the finite parameterization. -/
theorem literalOriginalAbsoluteNormalizationToQ_isFinite [CharZero K] :
    IsFinite (literalOriginalAbsoluteNormalizationToQ K) := by
  let e := literalOriginalAbsoluteNormalizationIsoSource K
  let f := literalSexticOriginalToQuotient K
  let _ : IsIso e.hom := e.isIso_hom
  let _ : IsFinite f := literalSexticOriginalToQuotient_isFinite K
  have hf : IsFinite (e.hom ≫ f) := inferInstance
  exact (congrArg (fun q => IsFinite q)
    (literalOriginalAbsoluteNormalizationIsoSource_over K)).mp hf

end EPIPaperISexticProj
