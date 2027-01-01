import EPIActualAmbientPreimage
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-! The exact parameter sequence for every invertible sheaf follows from
the single sequence for the structure sheaf. -/
namespace EPI.ExtRow.Thickening
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} {ε : Γ(X, ⊤)} {U : X.Modules}

theorem scalar_tensor (M : X.Modules) (r : Γ(X, ⊤)) :
    (tensorLeft M).map (globalSectionsSmul (line X) r) =
      globalSectionsSmul (M ⊗ line X) r := by
  let s := (line X).unitHomEquivTop (𝟙 (line X))
  have a : M.tensorWithSection s = (ρ_ M).inv := by
    rw [tensorWithSection_def]
    have a₀ : (line X).unitHomEquivTop.symm s = 𝟙 (line X) :=
      (line X).unitHomEquivTop.symm_apply_apply _
    rw [a₀]
    exact (congrArg ((ρ_ M).inv ≫ ·) (whiskerLeft_id M (line X))).trans
      (Category.comp_id _)
  have hs : IsIso (M.tensorWithSection s) := by rw [a]; infer_instance
  apply (cancel_epi (M.tensorWithSection s)).mp
  change M.tensorWithSection s ≫ M ◁ (globalSectionsSmul (line X) r) = _
  rw [tensorWithSection_comp_whiskerLeft,globalSectionsSmul_app_top_apply,tensorWithSection_smul]

variable (T : Thickening ε U) (M : InvertibleSheaf X)

theorem mono_tensor : Mono ((tensorLeft M.obj).map T.i) := by
  have hi : Mono T.i := T.short.mono_f
  have hm : Mono (T.i ▷ M.obj) := by
    have e := M.tensorRightDualEquivalence.inverse.map_mono T.i
    rw [InvertibleSheaf.tensorRightDualEquivalence_inverse] at e
    exact e
  exact mono_of_mono_fac (BraidedCategory.braiding_naturality_right M.obj T.i)

def overLine : ExtRow (M.obj ⊗ U) (M.obj ⊗ U) where
  E := M.obj
  i := (tensorLeft M.obj).map T.i ≫ (ρ_ M.obj).hom
  p := (ρ_ M.obj).inv ≫ (tensorLeft M.obj).map T.p
  w := by rw [Category.assoc,Iso.hom_inv_id_assoc,← Functor.map_comp,T.w,Functor.map_zero]
  short := by
    let S := T.row.sc.map (tensorLeft M.obj)
    have h : S.ShortExact := T.row.map_short_of_mono _ (T.mono_tensor M)
    refine ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := S) (Iso.refl _) (ρ_ M.obj) (Iso.refl _) ?_ ?_) h
    · rw [Iso.refl_hom,Category.id_comp]; rfl
    · exact ((ρ_ M.obj).hom_inv_id_assoc ((tensorLeft M.obj).map T.p)).trans
        (Category.comp_id S.g).symm

theorem parameter_line :
    globalSectionsSmul (T.overLine M).E ε = (T.overLine M).p ≫ (T.overLine M).i := by
  change globalSectionsSmul M.obj ε = ((ρ_ M.obj).inv ≫ (tensorLeft M.obj).map T.p) ≫
    (tensorLeft M.obj).map T.i ≫ (ρ_ M.obj).hom
  rw [Category.assoc,← Category.assoc ((tensorLeft M.obj).map T.p),
    ← Functor.map_comp,← T.parameter,scalar_tensor]
  exact ((globalSectionsSmul_naturality_assoc (ρ_ M.obj).inv ε (ρ_ M.obj).hom).symm.trans
    (by rw [Iso.inv_hom_id,Category.comp_id])).symm

end
end EPI.ExtRow.Thickening
