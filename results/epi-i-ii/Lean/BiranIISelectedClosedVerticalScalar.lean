import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The original selected ideal in a chosen scalar fibre is the same literal
closed vertical component base changed from the physical K-cut. Both arrows
to the old closed label and to the selected ambient scheme are preserved. -/
namespace BiranII.SelectedClosedVerticalScalar
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_selected_closed_label_is_scalar_pullback
    {Z S S' : Scheme.{u}} (f : Z ⟶ S) (α : S' ⟶ S)
    (I : Z.IdealSheafData) :
    let a := pullback.fst f α
    let I' := I.comap a
    let fI := I.subschemeι ≫ f
    ∃ e : pullback fI α ≅ I'.subscheme,
      e.hom ≫ I'.subschemeι ≫ a = pullback.fst fI α ≫ I.subschemeι ∧
      e.hom ≫ (I.comapIso a).hom ≫ pullback.snd a I.subschemeι = pullback.fst fI α ∧
      e.hom ≫ I'.subschemeι ≫ pullback.snd f α = pullback.snd fI α := by
  intro a I' fI
  have H₀ := IsPullback.of_hasPullback fI α
  have Hₐ := IsPullback.of_hasPullback f α
  let j : pullback fI α ⟶ pullback f α :=
    Hₐ.lift (pullback.fst fI α ≫ I.subschemeι) (pullback.snd fI α)
      (by rw [Category.assoc]; exact H₀.w)
  have Hj : IsPullback (pullback.fst fI α) j I.subschemeι a := H₀.of_bot' Hₐ
  let e : pullback fI α ≅ I'.subscheme := Hj.flip.isoPullback ≪≫ (I.comapIso a).symm
  have h : e.hom ≫ I'.subschemeι = j := by
    change (Hj.flip.isoPullback.hom ≫ (I.comapIso a).inv) ≫ I'.subschemeι = j
    rw [Category.assoc, Scheme.IdealSheafData.comapIso_inv_subschemeι]
    exact Hj.flip.isoPullback_hom_fst
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h]
    exact Hj.w.symm
  · change (Hj.flip.isoPullback.hom ≫ (I.comapIso a).inv) ≫
      (I.comapIso a).hom ≫ pullback.snd a I.subschemeι = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact Hj.flip.isoPullback_hom_snd
  · rw [← Category.assoc, h]
    exact Hₐ.lift_snd _ _ _

theorem actual_selected_closed_label_is_proper_over_selected_base
    {Z S S' : Scheme.{u}} (f : Z ⟶ S) (α : S' ⟶ S)
    (I : Z.IdealSheafData) [IsProper f] :
    let a := pullback.fst f α
    IsProper ((I.comap a).subschemeι ≫ pullback.snd f α) := by
  intro a
  obtain ⟨e,_,_,he⟩ := actual_selected_closed_label_is_scalar_pullback f α I
  have h : IsProper (pullback.snd (I.subschemeι ≫ f) α) :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback (I.subschemeι ≫ f) α) inferInstance
  have hc : IsProper (e.hom ≫ ((I.comap a).subschemeι ≫ pullback.snd f α)) := by
    rw [he]
    exact h
  let _ : IsProper (e.hom ≫ ((I.comap a).subschemeι ≫ pullback.snd f α)) := hc
  have hn : IsProper (e.inv ≫ (e.hom ≫ ((I.comap a).subschemeι ≫ pullback.snd f α))) :=
    inferInstance
  rw [Iso.inv_hom_id_assoc] at hn
  exact hn

end
end BiranII.SelectedClosedVerticalScalar
