import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Thin native open restriction for ideal sections, by the actual
closed Cartesian square. The calculation is the arbitrary-open version
of pinned Mathlib ker_ideal_of_isPullback_of_isOpenImmersion, retaining
the actual scheme inclusion and native appIso. No flat ideal-pullback
or quasicoherent theory is needed. -/
noncomputable section
namespace EPI.ActualNativeIdealOpenSectionRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X Y : Scheme.{u}} (I : Y.IdealSheafData) (j : X ⟶ Y)
  [IsOpenImmersion j]
private abbrev C := I.comap j

/-- The original ideal section and the inverse-image ideal section are
the same element under the literal open-immersion coefficient iso. -/
theorem actual_native_ideal_open_sections_iff (U : X.Opens) (s : Γ(X,U)) :
    s∈(C I j).sections U ↔ (j.appIso U).inv s∈I.sections (j ''ᵁ U) := by
  let C' := C I j
  let k : C'.subscheme ⟶ I.subscheme :=
    Scheme.IdealSheafData.subschemeMap C' I j (I.le_map_comap j)
  have H : IsPullback C'.subschemeι k j I.subschemeι :=
    .of_iso_pullback ⟨(Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _).symm⟩
      (I.comapIso j) (by simp [C']) (by simp [k,C'])
  let _ : IsOpenImmersion k := MorphismProperty.of_isPullback H inferInstance
  have h : k ''ᵁ C'.subschemeι ⁻¹ᵁ U = I.subschemeι ⁻¹ᵁ j ''ᵁ U :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H U
  let e : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ j ''ᵁ U) ≅
      Γ(C'.subscheme, C'.subschemeι ⁻¹ᵁ U) :=
    I.subscheme.presheaf.mapIso (eqToIso h).op ≪≫ k.appIso _
  have he : (j.appIso U).inv ≫ I.subschemeι.app _ = C'.subschemeι.app U ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simp only [Scheme.Hom.app_eq_appLE, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
      eqToHom_op, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, e, Scheme.Hom.appLE_comp_appLE, H.w]
  rw [C'.mem_sections_iff, I.mem_sections_iff]
  have hs : I.subschemeι.app (j ''ᵁ U) ((j.appIso U).inv s) =
      e.inv (C'.subschemeι.app U s) := ConcreteCategory.congr_hom he s
  rw [hs]
  exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso e.inv).1).symm

theorem actual_native_ideal_open_sections_hom_iff (U : X.Opens) (s : Γ(Y,j ''ᵁ U)) :
    (j.appIso U).hom s∈(C I j).sections U ↔ s∈I.sections (j ''ᵁ U) := by
  simpa only [Iso.hom_inv_id_apply] using
    actual_native_ideal_open_sections_iff I j U ((j.appIso U).hom s)

end EPI.ActualNativeIdealOpenSectionRestriction
