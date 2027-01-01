import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Restrict exactly the given native closed marked Rees chart to a labelled
vertical component using the same-open comparison. Both native arrows are
read back on the actual pullback; no new Rees model or gluing is asserted. -/
namespace BiranII.SecondPhysicalVerticalMarkedReesCore
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem same_physical_marked_rees_chart_on_vertical_component
    {X F Ev B Z P : Scheme.{u}} (V : X.affineOpens)
    (cut : F ⟶ X) (v : Ev ⟶ F) (z : Z ⟶ F)
    (q : B ⟶ Spec Γ(X, V.val)) (j : B ⟶ F) (p : P ⟶ B) (ℓ : P ⟶ Z)
    (e : pullback V.val.ι (v ≫ cut) ≅ pullback V.val.ι cut)
    (_he : e.hom ≫ pullback.snd V.val.ι cut = pullback.snd V.val.ι (v ≫ cut) ≫ v)
    (_Hsub : IsPullback j q cut (show IsAffineOpen V.val from V.property).fromSpec)
    (_HL : IsPullback p ℓ j z) :
    ∃ (jV : B ⟶ Ev) (ℓV : P ⟶ pullback z v),
      jV ≫ v = j ∧ ℓV ≫ pullback.fst z v = ℓ ∧
      ℓV ≫ pullback.snd z v = p ≫ jV ∧
      IsPullback p ℓV jV (pullback.snd z v) ∧
      IsOpenImmersion jV ∧ IsOpenImmersion ℓV := by
  let iv : V.val.toScheme ≅ Spec Γ(X, V.val) := (show IsAffineOpen V.val from V.property).isoSpec
  have H₀ : IsPullback (q ≫ iv.inv) j V.val.ι cut :=
    _Hsub.flip.of_iso (Iso.refl _) iv.symm (Iso.refl _) (Iso.refl _)
      (by simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
      (by
        rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
        exact (show IsAffineOpen V.val from V.property).isoSpec_inv_ι.symm)
      (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
  let w := H₀.isoPullback
  let jV : B ⟶ Ev := (w.hom ≫ e.inv) ≫ pullback.snd V.val.ι (v ≫ cut)
  have heinv : e.inv ≫ pullback.snd V.val.ι (v ≫ cut) ≫ v = pullback.snd V.val.ι cut := by
    rw [← _he, Iso.inv_hom_id_assoc]
  have hjV : jV ≫ v = j := by
    change ((w.hom ≫ e.inv) ≫ pullback.snd V.val.ι (v ≫ cut)) ≫ v = j
    rw [Category.assoc, Category.assoc, heinv]
    exact H₀.isoPullback_hom_snd
  have hcomm : ℓ ≫ z = (p ≫ jV) ≫ v :=
    _HL.w.symm.trans ((congrArg (p ≫ ·) hjV.symm).trans (Category.assoc p jV v).symm)
  let ℓV : P ⟶ pullback z v := pullback.lift ℓ (p ≫ jV) hcomm
  have hfst : ℓV ≫ pullback.fst z v = ℓ := pullback.lift_fst _ _ _
  have hsnd : ℓV ≫ pullback.snd z v = p ≫ jV := pullback.lift_snd _ _ _
  have HH : IsPullback p (ℓV ≫ pullback.fst z v) (jV ≫ v) z := by
    rw [hfst,hjV]
    exact _HL
  have HV : IsPullback p ℓV jV (pullback.snd z v) :=
    HH.of_bot hsnd.symm (IsPullback.of_hasPullback z v).flip
  have ho : IsOpenImmersion jV := by
    change IsOpenImmersion ((w.hom ≫ e.inv) ≫ pullback.snd V.val.ι (v ≫ cut))
    infer_instance
  exact ⟨jV,ℓV,hjV,hfst,hsnd,HV,ho,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) HV ho⟩

end
end BiranII.SecondPhysicalVerticalMarkedReesCore
