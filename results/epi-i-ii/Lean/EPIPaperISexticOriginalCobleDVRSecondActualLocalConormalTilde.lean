import EPIActualNativeAffineClosedConormalTilde
import EPIActualNativeIdealOpenModuleRestriction
import EPIPaperISexticOriginalCobleDVRSecondCenterAffineChart

/-! Localize the global native conormal module of the SAME original
second centre to its actual affine Gamma chart. The original closed
center inclusion, original first-family affine open, and literal
quotient morphism retain their genuine Cartesian compatibility. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Modules
open EPI.ActualNativeAffineClosedConormalTilde
open EPI.ActualNativeIdealOpenModuleRestriction EPI.ActualNativeIdealOpenSectionRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
variable (U : (F K v).affineOpens)
private abbrev R := Γ(F K v,U.val)
private abbrev J := (I K v).ideal U
private abbrev Q := CommRingCat.of ((R K v U) ⧸ J K v U)
private abbrev u := U.property.fromSpec
private abbrev b := originalCobleDVRSecondCenterAffineChart K v U
private abbrev q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J K v U)))

private theorem sections_map_eq_of_open_eq {X : Scheme.{u}} (D : X.IdealSheafData)
    {A B : X.Opens} (h : A=B) :
    (D.sections B).map (X.presheaf.map (eqToHom h).op).hom = D.sections A := by
  subst B
  simp

theorem original_Coble_DVR_second_actual_affine_centre_top_map :
    (J K v U).map (algebraMap (R K v U) Γ(Spec (R K v U),⊤)) =
      ((I K v).comap (u K v U)).sections ⊤ := by
  let f := u K v U
  let _ : IsOpenImmersion f := IsAffineOpen.isOpenImmersion_fromSpec U.property
  let hImg : f ''ᵁ ⊤ = U.val :=
    (Scheme.Hom.image_top_eq_opensRange f).trans U.property.opensRange_fromSpec
  let e₀ : Γ(F K v,U.val) ≅ Γ(F K v, f ''ᵁ ⊤) :=
    (F K v).presheaf.mapIso (eqToIso hImg).op
  let e := e₀ ≪≫ f.appIso ⊤
  have hTop : (I K v).sections (f ''ᵁ ⊤) =
      ((I K v).sections U.val).map e₀.hom.hom :=
    (sections_map_eq_of_open_eq (I K v) hImg).symm
  have hAlg : e.hom.hom = algebraMap (R K v U) Γ(Spec (R K v U),⊤) := by
    have h₀ : e.hom = f.appLE U.val ⊤ (eq_top_iff.mp U.property.fromSpec_preimage_self) := by
      change (F K v).presheaf.map (eqToHom hImg).op≫(f.appIso ⊤).hom=_
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    rw [h₀]
    change (f.app U.val≫(Spec (R K v U)).presheaf.map
        (homOfLE (eq_top_iff.mp U.property.fromSpec_preimage_self)).op).hom=_
    rw [U.property.fromSpec_app_self, IsAffineOpen.algebraMap_Spec_obj]
    rw [Category.assoc, ← Functor.map_comp]
    have hId : (eqToHom U.property.fromSpec_preimage_self).op≫
        (homOfLE (eq_top_iff.mp U.property.fromSpec_preimage_self)).op =
          (homOfLE (le_top : (⊤ : (Spec (R K v U)).Opens)≤⊤)).op :=
      Subsingleton.elim _ _
    rw [hId]
  have hMap : (J K v U).map (algebraMap (R K v U) Γ(Spec (R K v U),⊤)) =
      ((I K v).sections (f ''ᵁ ⊤)).map (f.appIso ⊤).hom.hom := by
    calc
      _ = (J K v U).map e.hom.hom :=
        congrArg (fun φ : R K v U →+* Γ(Spec (R K v U),⊤) => (J K v U).map φ) hAlg.symm
      _ = ((I K v).sections U.val).map e.hom.hom :=
        congrArg (fun L : Ideal (R K v U) => L.map e.hom.hom)
          ((I K v).sections_eq_ideal U).symm
      _ = (((I K v).sections U.val).map e₀.hom.hom).map (f.appIso ⊤).hom.hom :=
        (Ideal.map_map e₀.hom.hom (f.appIso ⊤).hom.hom).symm
      _ = _ := congrArg (fun L : Ideal Γ(F K v,f ''ᵁ ⊤) => L.map (f.appIso ⊤).hom.hom)
        hTop.symm
  rw [hMap]
  ext s
  constructor
  · intro hs
    obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).hom).2).mp hs
    exact (actual_native_ideal_open_sections_hom_iff (I K v) f ⊤ x).mpr hx
  · intro hs
    let x := (f.appIso ⊤).inv s
    exact (Ideal.mem_map_iff_of_surjective _
      (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).hom).2).mpr
      ⟨x,(actual_native_ideal_open_sections_iff (I K v) f ⊤ s).mp hs,
        (f.appIso ⊤).inv_hom_id_apply s⟩

/-- The original global conormal on the actual affine chart of Gamma is
canonically associated to the literal coefficient ideal's conormal. -/
def originalCobleDVRSecondActualLocalConormalTildeIso :
    (Scheme.Modules.pullback (b K v U)).obj ((Scheme.Modules.pullback (c K v)).obj (I K v).sheaf) ≅
      tilde (ModuleCat.of (Q K v U) (J K v U).Cotangent) := by
  let _ : IsOpenImmersion (u K v U) := IsAffineOpen.isOpenImmersion_fromSpec U.property
  exact (pullbackComp (b K v U) (c K v)).app (I K v).sheaf ≪≫
    (pullbackCongr (originalCobleDVRSecondCenterAffineChart_over_first K v U)).app (I K v).sheaf ≪≫
    ((pullbackComp (q K v U) (u K v U)).app (I K v).sheaf).symm ≪≫
    (Scheme.Modules.pullback (q K v U)).mapIso (actualNativeOpenIdealPullbackIso (I K v) (u K v U)) ≪≫
    actualNativeAffineClosedConormalTildeIso ((I K v).comap (u K v U)) (J K v U)
      (original_Coble_DVR_second_actual_affine_centre_top_map K v U)

end EPIPaperISexticProj.E0AlgebraicSpecialization
