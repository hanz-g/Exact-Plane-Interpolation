import EPIPaperISexticOriginalCobleStrictTransformRestriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! Read the original strict-transform ideal on genuine affine opens of
the old punctured arm. The coefficient map is literally π.appLE on its
two actual ambient images, not an arbitrary equivalent ring map. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

abbrev originalCobleOldPuncturedToPlane :=
  originalCobleOldPuncturedLeg K ≫ originalCobleGluedOldProjection K

theorem originalCobleOldPuncturedToPlane_isOpenImmersion :
    IsOpenImmersion (originalCobleOldPuncturedToPlane K) := by
  let U := originalCobleMarkedPlaneComplement K
  let π := originalCobleGluedOldProjection K
  let e := originalCobleGluedOldComplementIso K
  have h : e.hom ≫ U.ι = originalCobleOldPuncturedToPlane K :=
    (congrArg (fun f => f ≫ U.ι) (originalCobleGluedOldComplementIso_hom K)).trans
      (morphismRestrict_ι π U)
  exact (congrArg (fun f : (π ⁻¹ᵁ U).toScheme ⟶ originalPlane K => IsOpenImmersion f) h).mp
    (inferInstance : IsOpenImmersion (e.hom ≫ U.ι))

attribute [local instance] originalCobleOldPuncturedToPlane_isOpenImmersion

private theorem oldImage_le_preimage_planeImage (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    originalCobleOldPuncturedLeg K ''ᵁ A ≤ (originalCobleGluedOldProjection K) ⁻¹ᵁ
      (originalCobleOldPuncturedToPlane K ''ᵁ A) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,rfl⟩

/-- The native scalar pullback for the same π, on exactly the two actual
image opens. The restriction arguments are part of the arrow. -/
def originalCobleOldPuncturedSectionPull (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    Γ(originalPlane K, originalCobleOldPuncturedToPlane K ''ᵁ A) ⟶
      Γ(OriginalCobleGluedOldArm K, originalCobleOldPuncturedLeg K ''ᵁ A) :=
  (originalCobleGluedOldProjection K).appLE _ _ (oldImage_le_preimage_planeImage K A)

private theorem sectionPull_comp_appIso (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    originalCobleOldPuncturedSectionPull K A ≫
      ((originalCobleOldPuncturedOpen K).ι.appIso A).hom =
        ((originalCobleOldPuncturedToPlane K).appIso A).hom := by
  let j := (originalCobleOldPuncturedOpen K).ι
  let π := originalCobleGluedOldProjection K
  let g := originalCobleOldPuncturedToPlane K
  let _ : IsOpenImmersion g := originalCobleOldPuncturedToPlane_isOpenImmersion K
  have eqJ := j.appIso_hom' A
  have eqG := g.appIso_hom' A
  have h₁ : A ≤ j ⁻¹ᵁ (j ''ᵁ A) := (j.preimage_image_eq A).ge
  have h₂ : j ''ᵁ A ≤ π ⁻¹ᵁ (g ''ᵁ A) := oldImage_le_preimage_planeImage K A
  change π.appLE (g ''ᵁ A) (j ''ᵁ A) h₂ ≫ (j.appIso A).hom = (g.appIso A).hom
  rw [eqJ,eqG]
  exact Scheme.Hom.appLE_comp_appLE j π (g ''ᵁ A) (j ''ᵁ A) A h₂ h₁

theorem originalCobleOldPuncturedSectionPull_bijective
    (A : (originalCobleOldPuncturedOpen K).toScheme.Opens) :
    Function.Bijective (originalCobleOldPuncturedSectionPull K A).hom := by
  let j := (originalCobleOldPuncturedOpen K).ι
  let g := originalCobleOldPuncturedToPlane K
  let _ : IsOpenImmersion g := originalCobleOldPuncturedToPlane_isOpenImmersion K
  let J := j.appIso A
  let G := g.appIso A
  let q := originalCobleOldPuncturedSectionPull K A
  have h : q ≫ J.hom = G.hom := sectionPull_comp_appIso K A
  have hq : q = G.hom ≫ J.inv := by
    calc
      q = (q ≫ J.hom) ≫ J.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := congrArg (fun v => v ≫ J.inv) h
  let _ : IsIso q := (congrArg (fun v => IsIso v) hq).mpr inferInstance
  exact ConcreteCategory.bijective_of_isIso q

private theorem mem_image_sections_iff_mem_comap {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (J : Y.IdealSheafData) (A : X.affineOpens)
    (a : Γ(Y, f ''ᵁ A.val)) :
    a ∈ J.sections (f ''ᵁ A.val) ↔
      (f.appIso A.val).hom.hom a ∈ (J.comap f).ideal A := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  let B : Y.affineOpens := ⟨f ''ᵁ A.val, A.property.image_of_isOpenImmersion f⟩
  let e := f.appIso A.val
  change a ∈ J.sections B.val ↔ e.inv.hom (e.hom.hom a) ∈ J.ideal B
  have h := e.commRingCatIsoToRingEquiv.symm_apply_apply a
  change e.inv.hom (e.hom.hom a) = a at h
  rw [h, J.sections_eq_ideal B]

/-- On every genuine affine open of the punctured arm, the original
projective sextic ideal and the actual strict-transform ideal are
identified by the native scalar pullback. -/
theorem originalCobleOldPuncturedSectionPull_mem (A : (originalCobleOldPuncturedOpen K).toScheme.affineOpens)
    (a : Γ(originalPlane K, originalCobleOldPuncturedToPlane K ''ᵁ A.val)) :
    a ∈ (literalSexticOriginalQuotientToPlane K).ker.sections (originalCobleOldPuncturedToPlane K ''ᵁ A.val) ↔
      (originalCobleOldPuncturedSectionPull K A.val).hom a ∈
        (originalCobleStrictTransformIdeal K).sections (originalCobleOldPuncturedLeg K ''ᵁ A.val) := by
  let j := (originalCobleOldPuncturedOpen K).ι
  let g := originalCobleOldPuncturedToPlane K
  let π := originalCobleGluedOldProjection K
  let I := (literalSexticOriginalQuotientToPlane K).ker
  let J := originalCobleStrictTransformIdeal K
  let _ : IsOpenImmersion g := originalCobleOldPuncturedToPlane_isOpenImmersion K
  let q := originalCobleOldPuncturedSectionPull K A.val
  let eJ := j.appIso A.val
  let eG := g.appIso A.val
  have hI : J.comap j = I.comap g :=
    (originalCobleStrictTransformIdeal_restrict_eq_pulled K).trans
      (Scheme.IdealSheafData.comap_comp I j π).symm
  have hCmp : q ≫ eJ.hom = eG.hom := sectionPull_comp_appIso K A.val
  have hRead : eJ.hom.hom (q.hom a) = eG.hom.hom a :=
    congrArg (fun f : Γ(originalPlane K, g ''ᵁ A.val) ⟶
      Γ((originalCobleOldPuncturedOpen K).toScheme, A.val) => f.hom a) hCmp
  calc
    _ ↔ eG.hom.hom a ∈ (I.comap g).ideal A := mem_image_sections_iff_mem_comap g I A a
    _ ↔ eJ.hom.hom (q.hom a) ∈ (J.comap j).ideal A := by rw [hRead,hI]
    _ ↔ _ := (mem_image_sections_iff_mem_comap j J A (q.hom a)).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
