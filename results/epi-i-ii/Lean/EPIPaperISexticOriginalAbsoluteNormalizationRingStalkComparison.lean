import EPIPaperISexticOriginalAbsoluteNormalizationDefectAdditiveStalk
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-! Identify the actual normalization defect stalk with the cokernel in
abelian groups of the forgotten original ring-stalk map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
open E0AlgebraicSpecialization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

abbrev originalRingToAddCommGrp :
    CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

private def originalRingForgetStalkIso {X : TopCat.{u}}
    (F : X.Presheaf CommRingCat.{u}) (y : X) :
    originalRingToAddCommGrp.obj (F.stalk y) ≅
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).obj
        (F ⋙ originalRingToAddCommGrp) :=
  preservesColimitIso originalRingToAddCommGrp ((OpenNhds.inclusion y).op ⋙ F)

private theorem originalRingForgetStalkIso_naturality {X : TopCat.{u}}
    {F G : X.Presheaf CommRingCat.{u}} (a : F ⟶ G) (y : X) :
    originalRingToAddCommGrp.map ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} y).map a) ≫
        (originalRingForgetStalkIso G y).hom =
      (originalRingForgetStalkIso F y).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
          (Functor.whiskerRight a originalRingToAddCommGrp) := by
  let e := preservesColimitNatIso (J := (OpenNhds y)ᵒᵖ) originalRingToAddCommGrp
  exact e.hom.naturality (Functor.whiskerLeft (OpenNhds.inclusion y).op a)

private def originalStructureAdditivePresheafIso (X : Scheme.{u}) :
    (Scheme.Modules.toPresheaf X).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      X.presheaf ⋙ originalRingToAddCommGrp :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V i
    apply AddCommGrpCat.ext
    intro a
    rfl)

variable (K : Type u) [Field K]

private def originalNormalizedPushforwardAdditivePresheafIso :
    (Scheme.Modules.toPresheaf (LiteralSexticQuotientProj K)).obj
        (literalOriginalAbsNormalizedModulePushforward K) ≅
      literalOriginalAbsNormalizationPushforward K ⋙ originalRingToAddCommGrp :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V i
    apply AddCommGrpCat.ext
    intro a
    rfl)

private theorem originalNormalizationAdditivePresheafSquare :
    (Scheme.Modules.toPresheaf (LiteralSexticQuotientProj K)).map
        (literalOriginalAbsNormalizationModuleArrow K) ≫
        (originalNormalizedPushforwardAdditivePresheafIso K).hom =
      (originalStructureAdditivePresheafIso (LiteralSexticQuotientProj K)).hom ≫
        Functor.whiskerRight (literalOriginalAbsoluteNormalizationToQ K).c
          originalRingToAddCommGrp := by
  ext U a
  exact literalOriginalAbsNormalizationModuleArrow_app K U.unop a

/-- The exact cokernel of the forgotten original ring-stalk arrow, not a ring
cokernel and not a stalk at a selected point of the normalization. -/
def literalOriginalNormalizationDefect_ringStalkCokernelIso
    (y : LiteralSexticQuotientProj K) :
    ((Scheme.Modules.toPresheaf (LiteralSexticQuotientProj K)).obj
      (literalOriginalAbsNormalizationDefect K)).stalk y ≅
        cokernel (originalRingToAddCommGrp.map
          (literalOriginalAbsNormalizationPushforwardStalkMap K y)) := by
  let X := LiteralSexticQuotientProj K
  let E := Scheme.Modules.toPresheaf X
  let T := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y
  let n := literalOriginalAbsoluteNormalizationToQ K
  let P := literalOriginalAbsNormalizationPushforward K
  let a := originalStructureAdditivePresheafIso X
  let b := originalNormalizedPushforwardAdditivePresheafIso K
  let i := originalRingForgetStalkIso X.presheaf y
  let j := originalRingForgetStalkIso P y
  let q := E.map (literalOriginalAbsNormalizationModuleArrow K)
  let v := Functor.whiskerRight n.c originalRingToAddCommGrp
  let f := T.map q
  let g := originalRingToAddCommGrp.map (literalOriginalAbsNormalizationPushforwardStalkMap K y)
  let eL := T.mapIso a ≪≫ i.symm
  let eR := T.mapIso b ≪≫ j.symm
  have hRing : g ≫ j.hom = i.hom ≫ T.map v :=
    originalRingForgetStalkIso_naturality n.c y
  have hAdd : f ≫ T.map b.hom = T.map a.hom ≫ T.map v :=
    (T.map_comp q b.hom).symm.trans
      ((congrArg (fun z => T.map z) (originalNormalizationAdditivePresheafSquare K)).trans
        (T.map_comp a.hom v))
  have hSq : f ≫ eR.hom = eL.hom ≫ g := by
    apply (cancel_mono j.hom).mp
    have hLeft : (f ≫ eR.hom) ≫ j.hom = f ≫ T.map b.hom := by
      change (f ≫ T.map b.hom ≫ j.inv) ≫ j.hom = _
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hRight : (eL.hom ≫ g) ≫ j.hom = T.map a.hom ≫ T.map v := by
      change ((T.map a.hom ≫ i.inv) ≫ g) ≫ j.hom = _
      simp only [Category.assoc, hRing, Iso.inv_hom_id_assoc]
    exact hLeft.trans (hAdd.trans hRight.symm)
  exact literalOriginalNormalizationDefect_additiveStalkIso K y ≪≫
    cokernel.mapIso f g eL eR hSq

private theorem additiveCokernel_isZero_of_epi
    {R S : AddCommGrpCat.{u}} (f : R ⟶ S) [Epi f] : IsZero (cokernel f) := by
  have hπ : cokernel.π f = 0 := (cancel_epi f).mp (by
    simp only [cokernel.condition, comp_zero])
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (cokernel.π f)).mp
  simpa only [Category.comp_id, comp_zero] using hπ

variable [CharZero K]

/-- Away from the original A chart, the stalk of the actual normalization
defect sheaf is zero as an additive group. -/
theorem literalOriginalNormalizationDefect_additiveStalk_isZero_off_A
    (y : LiteralSexticQuotientProj K) (hy : y ∉ literalSexticQuotientY0Open K) :
    IsZero (((Scheme.Modules.toPresheaf (LiteralSexticQuotientProj K)).obj
      (literalOriginalAbsNormalizationDefect K)).stalk y) := by
  let f := literalOriginalAbsNormalizationPushforwardStalkMap K y
  have hf : Function.Bijective f.hom := originalNormalizationOffY0StalkMap_bijective K y hy
  let e := (RingEquiv.ofBijective f.hom hf).toCommRingCatIso
  have hE : e.hom = f := CommRingCat.hom_ext rfl
  let _ : IsIso f := by rw [← hE]; infer_instance
  have hZero : IsZero (cokernel (originalRingToAddCommGrp.map f)) :=
    additiveCokernel_isZero_of_epi _
  exact hZero.of_iso (literalOriginalNormalizationDefect_ringStalkCokernelIso K y)

end EPIPaperISexticProj
