import EPIPaperISexticOriginalAbsoluteNormalizationAdditiveSequence
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-! The canonical connecting arrow for the actual normalization sequence.
The comparison with H¹ still needs actual degree-zero surjectivity and
acyclicity of the middle sheaf; neither follows just from its finiteness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

abbrev OriginalNormalizationDefectH0 : Type u := (originalNormalizationAdditiveSequence K).X₃.H 0
abbrev OriginalNormalizationStructureH1 : Type u := (originalNormalizationAdditiveSequence K).X₁.H 1
abbrev OriginalNormalizationPushforwardH1 : Type u := (originalNormalizationAdditiveSequence K).X₂.H 1

def originalNormalizationDefectH0ToSections :
    OriginalNormalizationDefectH0 K ≃+ Γ(literalOriginalAbsNormalizationDefect K, ⊤) :=
  Sheaf.H.equiv₀ (originalNormalizationAdditiveSequence K).X₃
    (show IsTerminal (⊤ : (LiteralSexticQuotientProj K).Opens) from isTerminalTop)

def originalNormalizationConnectingH0H1 :
    OriginalNormalizationDefectH0 K →+ OriginalNormalizationStructureH1 K :=
  Sheaf.H.δ (originalNormalizationAdditiveSequence_shortExact K) 0 1 rfl

theorem originalNormalizationLongSequence_zero_one_exact :
    (Sheaf.H.longSequence (originalNormalizationAdditiveSequence_shortExact K) 0 1 rfl).Exact :=
  Sheaf.H.longSequence_exact (originalNormalizationAdditiveSequence_shortExact K) 0 1 rfl

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationH0_map_surjective
    (h : Function.Surjective (literalOriginalAbsoluteNormalizationToQ K).appTop) :
    Function.Surjective (Sheaf.H.map (originalNormalizationAdditiveSequence K).f 0) := by
  let S := originalNormalizationAdditiveSequence K
  let hT : IsTerminal (⊤ : (LiteralSexticQuotientProj K).Opens) := isTerminalTop
  let e₁ := Sheaf.H.equiv₀ S.X₁ hT
  let e₂ := Sheaf.H.equiv₀ S.X₂ hT
  intro y
  obtain ⟨a, ha⟩ := h (e₂ y)
  refine ⟨e₁.symm a, ?_⟩
  have ha' : S.f.hom.app (op (⊤ : (LiteralSexticQuotientProj K).Opens)) a = e₂ y := by
    change ((literalOriginalAbsNormalizationModuleArrow K).val.app
        (op (⊤ : (LiteralSexticQuotientProj K).Opens))).hom a = _
    exact (literalOriginalAbsNormalizationModuleArrow_app K ⊤ a).trans ha
  exact (Sheaf.H.equiv₀_symm_naturality hT S.f a).trans
    ((congrArg e₂.symm ha').trans (e₂.symm_apply_apply y))

set_option backward.isDefEq.respectTransparency false in
def originalNormalizationConnectingH0H1Iso
    (h₀ : Function.Surjective (literalOriginalAbsoluteNormalizationToQ K).appTop)
    (h₁ : Subsingleton (OriginalNormalizationPushforwardH1 K)) :
    OriginalNormalizationDefectH0 K ≃+ OriginalNormalizationStructureH1 K := by
  let S := originalNormalizationAdditiveSequence K
  let hS := originalNormalizationAdditiveSequence_shortExact K
  let δ := originalNormalizationConnectingH0H1 K
  apply AddEquiv.ofBijective δ
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    have hz : Sheaf.H.δ hS 0 1 rfl (x - y) = 0 :=
      (map_sub δ x y).trans (sub_eq_zero.mpr hxy)
    obtain ⟨b, hb⟩ := Sheaf.H.longSequence_exact₃ hS (x - y) rfl hz
    obtain ⟨a, ha⟩ := originalNormalizationH0_map_surjective K h₀ b
    have hzero : Sheaf.H.map S.g 0 (Sheaf.H.map S.f 0 a) = 0 := by
      have hcomp :
          AddCommGrpCat.ofHom (Sheaf.H.map S.f 0) ≫
            AddCommGrpCat.ofHom (Sheaf.H.map S.g 0) = 0 :=
        (Sheaf.H.longSequence_exact hS 0 1 rfl).zero 0
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hcomp) a
    exact hb.symm.trans ((congrArg (Sheaf.H.map S.g 0) ha).symm.trans hzero)
  · intro b
    have hz : Sheaf.H.map S.f 1 b = 0 := h₁.elim _ _
    exact Sheaf.H.longSequence_exact₁ hS b hz rfl

def originalNormalizationGlobalDefectToStructureH1
    (h₀ : Function.Surjective (literalOriginalAbsoluteNormalizationToQ K).appTop)
    (h₁ : Subsingleton (OriginalNormalizationPushforwardH1 K)) :
    Γ(literalOriginalAbsNormalizationDefect K, ⊤) ≃+ OriginalNormalizationStructureH1 K :=
  (originalNormalizationDefectH0ToSections K).symm.trans
    (originalNormalizationConnectingH0H1Iso K h₀ h₁)

end EPIPaperISexticProj
