import EPIActualNativeIdealOpenSectionRestriction

/-! Actual open restriction of the native ideal module, with its included
section readback. Only actual section ideal membership from the closed
Cartesian square is used; no principal-generator or flat regularity
hypothesis is imposed on the codimension-two centre. -/
noncomputable section
namespace EPI.ActualNativeIdealOpenModuleRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open scoped AlgebraicGeometry
open EPI.ActualNativeIdealOpenSectionRestriction
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}} (I : Y.IdealSheafData) (j : X ⟶ Y)
  [IsOpenImmersion j]
private abbrev C := I.comap j
private abbrev inc : I.sheaf.restrict j ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (restrictFunctor j).map I.sheafι ≫ (restrictUnitIso j).hom

private theorem inc_read (U : X.Opens) (t : Γ(I.sheaf.restrict j,U)) :
    (inc I j).app U t=(j.appIso U).hom
      (I.sheafι.app (j ''ᵁ U) ((I.sheaf.restrictAppIso j U).hom t)) := rfl

private theorem inc_mem (U : X.Opens) (t : Γ(I.sheaf.restrict j,U)) :
    (inc I j).app U t∈(C I j).sections U := by
  let a : Γ(X,U) := (inc I j).app U t
  let b : Γ(Y,j ''ᵁ U) := I.sheafι.app (j ''ᵁ U) ((I.sheaf.restrictAppIso j U).hom t)
  have h : a=(j.appIso U).hom b := inc_read I j U t
  have hb : b∈I.sections (j ''ᵁ U) := I.sheafι_app_mem _ _
  have h' := (actual_native_ideal_open_sections_hom_iff I j U b).mpr hb
  exact (congrArg (fun z : Γ(X,U) => z∈(I.comap j).sections U) h).mpr h'

/-- The honest restriction map into the native inverse-image ideal. -/
def actualNativeOpenIdealRestrictionHom :
    I.sheaf.restrict j ⟶ (C I j).sheaf :=
  (C I j).sheafLift (inc I j) (inc_mem I j)

theorem actualNativeOpenIdealRestrictionHom_read (U : X.Opens)
    (t : Γ(I.sheaf.restrict j,U)) :
    (C I j).sheafι.app U ((actualNativeOpenIdealRestrictionHom I j).app U t) =
      (j.appIso U).hom
        (I.sheafι.app (j ''ᵁ U) ((I.sheaf.restrictAppIso j U).hom t)) := by
  have h := (C I j).sheafLift_ι (inc I j) (inc_mem I j)
  have h' := congrArg (fun f : I.sheaf.restrict j ⟶ SheafOfModules.unit X.ringCatSheaf =>
    f.app U t) h
  exact h'.trans (inc_read I j U t)

private theorem actualNativeOpenIdealRestrictionHom_isIso :
    IsIso (actualNativeOpenIdealRestrictionHom I j) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b h
    have he := congrArg ((C I j).sheafι.app U) h
    rw [actualNativeOpenIdealRestrictionHom_read,
      actualNativeOpenIdealRestrictionHom_read] at he
    exact (ConcreteCategory.bijective_of_isIso (I.sheaf.restrictAppIso j U).hom).1
      (I.sheafι_app_injective _ ((ConcreteCategory.bijective_of_isIso (j.appIso U).hom).1 he))
  · intro s
    let a : Γ(X,U) := (C I j).sheafι.app U s
    let b := (j.appIso U).inv a
    have hb : b∈I.sections (j ''ᵁ U) :=
      (actual_native_ideal_open_sections_iff I j U a).mp ((C I j).sheafι_app_mem U s)
    let t := (I.sheaf.restrictAppIso j U).inv (I.sectionMk b hb)
    refine ⟨t, (C I j).sheafι_app_injective U ?_⟩
    rw [actualNativeOpenIdealRestrictionHom_read]
    simp only [t, Iso.inv_hom_id_apply, I.sheafι_app_sectionMk]
    change (j.appIso U).hom ((j.appIso U).inv a)=a
    exact (j.appIso U).inv_hom_id_apply a

/-- The native restriction isomorphism, retaining the included section. -/
def actualNativeOpenIdealRestrictionIso :
    I.sheaf.restrict j ≅ (C I j).sheaf :=
  @asIso _ _ _ _ (actualNativeOpenIdealRestrictionHom I j)
    (actualNativeOpenIdealRestrictionHom_isIso I j)

/-- The genuine native pullback over the same open immersion. -/
def actualNativeOpenIdealPullbackIso :
    (Scheme.Modules.pullback j).obj I.sheaf ≅ (C I j).sheaf :=
  ((restrictFunctorIsoPullback j).app I.sheaf).symm ≪≫
    actualNativeOpenIdealRestrictionIso I j

end EPI.ActualNativeIdealOpenModuleRestriction
