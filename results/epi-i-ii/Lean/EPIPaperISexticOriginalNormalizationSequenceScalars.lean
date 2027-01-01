import EPIPaperISexticOriginalAbsoluteNormalizationDefectGlobalScalar
import EPIPaperISexticOriginalAbsoluteNormalizationAdditiveSequence

/-! Scalar endomorphisms of the actual additive normalization sequence.
The scalar is the pullback of the actual coefficient from Spec K. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev Q := LiteralSexticQuotientProj K
private abbrev R := (Q K).ringCatSheaf.obj
private abbrev F := originalSchemeModuleToAdditiveSheaf (Q K)
private abbrev T : ((Q K).Opens)ᵒᵖ := op (⊤ : (Q K).Opens)
private abbrev initT : IsInitial (T K) := initialOpOfTerminal isTerminalTop

def originalNormalizationCoefficientAtOpen (U : ((Q K).Opens)ᵒᵖ) :
    K →+* (R K).obj U :=
  ((R K).map ((initT K).to U)).hom.comp (originalNormalizationDefectGlobalCoefficientHom K)

private theorem originalNormalizationCoefficientAtOpen_map
    {U V : ((Q K).Opens)ᵒᵖ} (i : U ⟶ V) (a : K) :
    (R K).map i (originalNormalizationCoefficientAtOpen K U a) =
      originalNormalizationCoefficientAtOpen K V a := by
  let R := R K
  let t : T K ⟶ U := (initT K).to U
  let v : T K ⟶ V := (initT K).to V
  let r : R.obj (T K) := originalNormalizationDefectGlobalCoefficientHom K a
  have h : (R.map t ≫ R.map i) = R.map v :=
    (CategoryTheory.Functor.map_comp R t i).symm.trans
      (congrArg R.map (Subsingleton.elim (t ≫ i) v))
  change R.map i (R.map t r) = R.map v r
  exact congrArg (fun k : R.obj (T K) ⟶ R.obj V => k r) h

set_option backward.isDefEq.respectTransparency false in
def originalNormalizationAdditiveScalarEnd (M : (Q K).Modules) (a : K) :
    (F K).obj M ⟶ (F K).obj M := by
  refine ⟨{ app := fun U => ?_, naturality := ?_ }⟩
  · change AddCommGrpCat.of (M.val.obj U) ⟶ AddCommGrpCat.of (M.val.obj U)
    exact AddCommGrpCat.ofHom
      { toFun := fun x => originalNormalizationCoefficientAtOpen K U a • x
        map_zero' := smul_zero _
        map_add' := smul_add _ }
  · intro U V i
    apply AddCommGrpCat.ext
    intro x
    let xM : M.val.obj U := x
    let yM : M.val.obj V := M.val.map i xM
    symm
    change M.val.map i (originalNormalizationCoefficientAtOpen K U a • xM) =
      originalNormalizationCoefficientAtOpen K V a • yM
    exact (M.val.map_smul i (originalNormalizationCoefficientAtOpen K U a) xM).trans
      (congrArg (fun r : (R K).obj V => r • yM)
        (originalNormalizationCoefficientAtOpen_map K i a))

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationAdditiveScalarEnd_app
    (M : (Q K).Modules) (U : ((Q K).Opens)ᵒᵖ) (a : K) (x : M.val.obj U) :
    (originalNormalizationAdditiveScalarEnd K M a).hom.app U x =
      originalNormalizationCoefficientAtOpen K U a • x := rfl

set_option backward.isDefEq.respectTransparency false in
theorem originalNormalizationAdditiveScalarEnd_appTop
    (M : (Q K).Modules) (a : K) (x : Γ(M, ⊤)) :
    (originalNormalizationAdditiveScalarEnd K M a).hom.app (T K) x =
      originalNormalizationDefectGlobalCoefficientHom K a • x := by
  let t := (initT K).to (T K)
  have ht : t = 𝟙 (T K) := Subsingleton.elim _ _
  have ht' : (R K).map t = 𝟙 ((R K).obj (T K)) :=
    (congrArg (R K).map ht).trans (CategoryTheory.Functor.map_id (R K) _)
  let r : (R K).obj (T K) := originalNormalizationDefectGlobalCoefficientHom K a
  have h : originalNormalizationCoefficientAtOpen K (T K) a = r := by
    change (R K).map t r = r
    exact congrArg (fun k : (R K).obj (T K) ⟶ (R K).obj (T K) => k r) ht'
  let xM : M.val.obj (T K) := x
  change (originalNormalizationAdditiveScalarEnd K M a).hom.app (T K) xM =
    originalNormalizationDefectGlobalCoefficientHom K a • xM
  exact (originalNormalizationAdditiveScalarEnd_app K M (T K) a xM).trans
    (congrArg (fun r : (R K).obj (T K) => r • xM) h)

set_option backward.isDefEq.respectTransparency false in
private theorem originalNormalizationAdditiveScalarEnd_commutes
    {M N : (Q K).Modules} (f : M ⟶ N) (a : K) :
    originalNormalizationAdditiveScalarEnd K M a ≫ (F K).map f =
      (F K).map f ≫ originalNormalizationAdditiveScalarEnd K N a := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro x
  let xM : M.val.obj U := x
  let yN : N.val.obj U := f.val.app U xM
  change (f.val.app U) (originalNormalizationCoefficientAtOpen K U a • xM) =
    originalNormalizationCoefficientAtOpen K U a • yN
  exact (f.val.app U).hom.map_smul (originalNormalizationCoefficientAtOpen K U a) xM

def originalNormalizationAdditiveSequenceScalar (a : K) :
    originalNormalizationAdditiveSequence K ⟶ originalNormalizationAdditiveSequence K where
  τ₁ := originalNormalizationAdditiveScalarEnd K (originalNormalizationModuleSequence K).X₁ a
  τ₂ := originalNormalizationAdditiveScalarEnd K (originalNormalizationModuleSequence K).X₂ a
  τ₃ := originalNormalizationAdditiveScalarEnd K (originalNormalizationModuleSequence K).X₃ a
  comm₁₂ := originalNormalizationAdditiveScalarEnd_commutes K (originalNormalizationModuleSequence K).f a
  comm₂₃ := originalNormalizationAdditiveScalarEnd_commutes K (originalNormalizationModuleSequence K).g a

end EPIPaperISexticProj
