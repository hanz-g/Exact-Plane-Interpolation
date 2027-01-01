import EPIPaperISexticProjectiveCover
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-! Paper I, Lemma 2.4: the middle module of the actual normal extension is balanced when its
Ext-class is the Euler class, up to an isomorphism of the subline. The existence of the actual
normal and Euler extensions and the identification of their projective class are separate
geometric inputs. -/
noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open AlgebraicGeometry
set_option autoImplicit false

namespace EPIPaperI.OriginalBinaryNormalExtensionBalanced

universe w v u

private theorem middle_iso_of_extClass_compat
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (a : S.X₁ ≅ T.X₁) (b : S.X₃ ≅ T.X₃)
    (hclass : hS.extClass.comp (Ext.mk₀ a.hom) (add_zero 1) =
      (Ext.mk₀ b.hom).comp hT.extClass (zero_add 1)) :
    ∃ e : S.X₂ ≅ T.X₂, S.f ≫ e.hom = a.hom ≫ T.f ∧
      S.g ≫ b.hom = e.hom ≫ T.g := by
  let := HasDerivedCategory.standard C
  let F := DerivedCategory.singleFunctor C 0
  have hδ : hS.singleδ ≫
      (shiftFunctor (DerivedCategory C) (1 : ℤ)).map (F.map a.hom) =
      F.map b.hom ≫ hT.singleδ := by
    have h := congrArg (fun x : Ext.{w} S.X₃ T.X₁ 1 => x.hom) hclass
    simp only [Ext.comp_hom, Ext.mk₀_hom,
      ShortComplex.ShortExact.extClass_hom, ShiftedHom.comp_mk₀,
      ShiftedHom.mk₀_comp] at h
    change hS.singleδ ≫
      (shiftFunctor (DerivedCategory C) (1 : ℤ)).map (F.map a.hom) =
      F.map b.hom ≫ hT.singleδ at h
    exact h
  let E := Pretriangulated.isoTriangleOfIso₁₃ hS.singleTriangle hT.singleTriangle
    hS.singleTriangle_distinguished hT.singleTriangle_distinguished
    (F.mapIso a) (F.mapIso b) hδ
  let E₂ : F.obj S.X₂ ≅ F.obj T.X₂ :=
    { hom := E.hom.hom₂
      inv := E.inv.hom₂
      hom_inv_id := E.hom_inv_id_triangle_hom₂
      inv_hom_id := E.inv_hom_id_triangle_hom₂ }
  let e : S.X₂ ≅ T.X₂ := F.preimageIso E₂
  have he : F.map e.hom = E.hom.hom₂ := by
    change F.map (F.preimage E.hom.hom₂) = E.hom.hom₂
    exact F.map_preimage _
  have ha : E.hom.hom₁ = F.map a.hom := by
    simp only [E, Pretriangulated.isoTriangleOfIso₁₃_hom_hom₁,
      Functor.mapIso_hom]
  have hb : E.hom.hom₃ = F.map b.hom := by
    simp only [E, Pretriangulated.isoTriangleOfIso₁₃_hom_hom₃,
      Functor.mapIso_hom]
  refine ⟨e, ?_, ?_⟩
  · apply F.map_injective
    simp only [Functor.map_comp, he, ← ha]
    exact E.hom.comm₁
  · apply F.map_injective
    simp only [Functor.map_comp, he, ← hb]
    exact E.hom.comm₂

attribute [local instance] MvPolynomial.gradedAlgebra
abbrev J (K : Type u) [Field K] := Proj (EPIPaperISexticProj.grade K)
abbrev L (K : Type u) [Field K] (n : ℤ) : (J K).Modules :=
  Proj.twistingSheaf (EPIPaperISexticProj.grade K) n
abbrev O (K : Type u) [Field K] : (J K).Modules :=
  SheafOfModules.unit (J K).ringCatSheaf
abbrev Balanced (K : Type u) [Field K] : (J K).Modules :=
  L K (-2) ⊞ L K (-2)

/-- Native projective extension classes determine the actual middle
modules, with both normal sequence arrows preserved.  The Euler
middle module is the literal biproduct of the negative two twists,
not an extra balancing isomorphism premise. -/
theorem original_binary_normal_bundle_balanced_of_projective_extClass
    (K : Type u) [Field K] (N : (J K).Modules)
    (i : L K (-4) ⟶ N) (p : N ⟶ O K)
    (j : L K (-4) ⟶ Balanced K) (q : Balanced K ⟶ O K)
    (hi : i ≫ p = 0) (hj : j ≫ q = 0)
    (hN : (ShortComplex.mk i p hi).ShortExact)
    (hEuler : (ShortComplex.mk j q hj).ShortExact)
    (a : L K (-4) ≅ L K (-4))
    (hClass : hN.extClass.comp (Ext.mk₀ a.hom) (add_zero 1) =
        hEuler.extClass) :
    ∃ e : N ≅ Balanced K, i ≫ e.hom = a.hom ≫ j ∧ p = e.hom ≫ q := by
  have hClass' : hN.extClass.comp (Ext.mk₀ a.hom) (add_zero 1) =
      (Ext.mk₀ (Iso.refl (O K)).hom).comp hEuler.extClass (zero_add 1) := by
    simpa only [Iso.refl_hom, Ext.mk₀_id_comp] using hClass
  obtain ⟨e, he₁, he₂⟩ := middle_iso_of_extClass_compat
    hN hEuler a (Iso.refl (O K)) hClass'
  exact ⟨e, he₁, by simpa only [Iso.refl_hom, Category.comp_id] using he₂⟩

end EPIPaperI.OriginalBinaryNormalExtensionBalanced
