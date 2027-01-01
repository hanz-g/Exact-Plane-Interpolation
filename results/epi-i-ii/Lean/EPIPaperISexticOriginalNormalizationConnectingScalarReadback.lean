import EPIPaperISexticOriginalNormalizationSequenceScalars
import EPIPaperISexticOriginalAbsoluteNormalizationLongExact

/-! The genuine connecting map commutes with the actual original
coefficient endomorphisms. The H1 scalar action can then be bundled
independently; no transported-by-isomorphism action is used here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry EPIPaperISexticProj.OriginalNormalizationDefectGlobalActions

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

def originalNormalizationActualConnectingFromSections :
    OriginalNormalizationDefectGlobalSections K →+ OriginalNormalizationStructureH1 K :=
  (originalNormalizationConnectingH0H1 K).comp
    (originalNormalizationDefectH0ToSections K).symm.toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationConnectingFromSections_scalar_readback
    (a : K) (z : OriginalNormalizationDefectGlobalSections K) :
    originalNormalizationActualConnectingFromSections K (a • z) =
      Sheaf.H.map (originalNormalizationAdditiveSequenceScalar K a).τ₁ 1
        (originalNormalizationActualConnectingFromSections K z) := by
  let Q := LiteralSexticQuotientProj K
  let S := originalNormalizationAdditiveSequence K
  let hS := originalNormalizationAdditiveSequence_shortExact K
  let t := originalNormalizationAdditiveSequenceScalar K a
  let hT : IsTerminal (⊤ : Q.Opens) := isTerminalTop
  let e := originalNormalizationDefectH0ToSections K
  let δ := originalNormalizationConnectingH0H1 K
  have hRead : t.τ₃.hom.app (op (⊤ : Q.Opens)) z = a • z :=
    originalNormalizationAdditiveScalarEnd_appTop K (literalOriginalAbsNormalizationDefect K) a z
  have hzero : Sheaf.H.map t.τ₃ 0 (e.symm z) = e.symm (a • z) :=
    (Sheaf.H.equiv₀_symm_naturality hT t.τ₃ z).trans (congrArg e.symm hRead)
  have hn : δ (Sheaf.H.map t.τ₃ 0 (e.symm z)) = Sheaf.H.map t.τ₁ 1 (δ (e.symm z)) :=
    Sheaf.H.δ_naturality 0 1 rfl hS hS t (e.symm z)
  exact (congrArg δ hzero).symm.trans hn

end EPIPaperISexticProj
