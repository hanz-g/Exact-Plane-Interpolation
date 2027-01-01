import EPIPaperISexticOriginalNormalizationPrincipalPartsExact
import EPIPaperISexticOriginalAbsoluteNormalizationLongExact
import EPIPaperISexticOriginalNormalizationH0

/-! Exact-sequence step for the original n_*𝒪_N. The only hypothesis is
surjectivity on global sections of the actual principal-parts projection. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
private abbrev Q := LiteralSexticQuotientProj K

def OriginalNormalizationPrincipalPartsGammaSurjective : Prop :=
  Function.Surjective
    ((cokernel.π (originalNormalizationToCurveRationalSheaf K)).hom.app
      (op (⊤ : (Q K).Opens)))

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationPushforwardH1_subsingleton_of_principalPartsGamma
    (hΓ : OriginalNormalizationPrincipalPartsGammaSurjective K) :
    Subsingleton (OriginalNormalizationPushforwardH1 K) := by
  let S := originalNormalizationPrincipalPartsSequence K
  let hS := originalNormalizationPrincipalPartsSequence_shortExact K
  let hT : IsTerminal (⊤ : (Q K).Opens) := isTerminalTop
  let e₂ := Sheaf.H.equiv₀ S.X₂ hT
  let e₃ := Sheaf.H.equiv₀ S.X₃ hT
  have hg : Function.Surjective (Sheaf.H.map S.g 0) := by
    intro y
    obtain ⟨a, ha⟩ := hΓ (e₃ y)
    refine ⟨e₂.symm a, ?_⟩
    have hread : S.g.hom.app (op (⊤ : (Q K).Opens)) a = e₃ y := ha
    exact (Sheaf.H.equiv₀_symm_naturality hT S.g a).trans
      ((congrArg e₃.symm hread).trans (e₃.symm_apply_apply y))
  have hsmall : Subsingleton (S.X₂.H 1) := originalCurveRationalSheaf_H1_subsingleton K
  change Subsingleton (S.X₁.H 1)
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  have hf : Sheaf.H.map S.f 1 (x - y) = 0 := hsmall.elim _ _
  obtain ⟨z, hz⟩ := Sheaf.H.longSequence_exact₁ hS (x - y) hf rfl
  obtain ⟨w, hw⟩ := hg z
  have hcomp : AddCommGrpCat.ofHom (Sheaf.H.map S.g 0) ≫
      AddCommGrpCat.ofHom (Sheaf.H.δ hS 0 1 rfl) = 0 :=
    (Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1
  have hz0 : Sheaf.H.δ hS 0 1 rfl (Sheaf.H.map S.g 0 w) = 0 :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hcomp) w
  exact hz.symm.trans ((congrArg (Sheaf.H.δ hS 0 1 rfl) hw).symm.trans hz0)

def originalNormalizationAdditiveDefectToH1_of_principalPartsGamma [CharZero K]
    (hΓ : OriginalNormalizationPrincipalPartsGammaSurjective K) :
    Γ(literalOriginalAbsNormalizationDefect K, ⊤) ≃+ OriginalNormalizationStructureH1 K :=
  originalNormalizationGlobalDefectToStructureH1 K (originalNormalizationAppTop_bijective K).2
    (originalNormalizationPushforwardH1_subsingleton_of_principalPartsGamma K hΓ)

end EPIPaperISexticProj
