import BiranIISelectedClosedVerticalScalar
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! A genuine closed label lifted to the actual parameter cut: after
the same scalar pullback its local selected component is the actual
closed label of the selected central ambient scheme. Both the actual
ambient and the selected ground arrows are preserved, including the
original arrow before the cut. -/
namespace BiranII.SelectedClosedLiftScalarComponent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.SelectedClosedVerticalScalar
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_selected_closed_lift_scalar_component
    {Z X S S' : Scheme.{u}} (h : Z ⟶ X) [Mono h] (I : X.IdealSheafData)
    (j : I.subscheme ⟶ Z) (hj : j ≫ h = I.subschemeι)
    (f : Z ⟶ S) (α : S' ⟶ S) :
    let fI := j ≫ f
    let Zsel := pullback f α
    let a : Zsel ⟶ Z := pullback.fst f α
    let Inv := I.comap h
    let Isel := Inv.comap a
    ∃ e : pullback fI α ≅ Isel.subscheme,
      e.hom ≫ Isel.subschemeι ≫ a = pullback.fst fI α ≫ j ∧
      e.hom ≫ Isel.subschemeι ≫ pullback.snd f α = pullback.snd fI α ∧
      e.hom ≫ Isel.subschemeι ≫ a ≫ h = pullback.fst fI α ≫ I.subschemeι := by
  intro fI Zsel a Inv Isel
  have H : IsPullback j (𝟙 I.subscheme) h I.subschemeι :=
    IsPullback.of_vert_isIso_mono ⟨hj.trans (Category.id_comp _).symm⟩
  let eI : I.subscheme ≅ Inv.subscheme := H.isoPullback ≪≫ (I.comapIso h).symm
  have heI : eI.hom ≫ Inv.subschemeι = j := by
    change (H.isoPullback.hom ≫ (I.comapIso h).inv) ≫ Inv.subschemeι = j
    rw [Category.assoc, Scheme.IdealSheafData.comapIso_inv_subschemeι]
    exact H.isoPullback_hom_fst
  have HB : IsPullback (pullback.fst fI α ≫ eI.hom) (pullback.snd fI α)
      (Inv.subschemeι ≫ f) α := by
    refine (IsPullback.of_hasPullback fI α).of_iso
      (Iso.refl _) eI (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
    · change (j ≫ f) ≫ 𝟙 S = eI.hom ≫ (Inv.subschemeι ≫ f)
      rw [Category.comp_id,← Category.assoc,heI]
    · simp only [Iso.refl_hom,Category.id_comp,Category.comp_id]
  let θ := HB.isoPullback
  obtain ⟨eS,heS,_hInv,hGround⟩ := actual_selected_closed_label_is_scalar_pullback f α Inv
  let e : pullback fI α ≅ Isel.subscheme := θ ≪≫ eS
  have he : e.hom ≫ Isel.subschemeι ≫ a = pullback.fst fI α ≫ j := by
    calc
      _ = θ.hom ≫ (eS.hom ≫ Isel.subschemeι ≫ a) := by simp only [e,Iso.trans_hom,Category.assoc]
      _ = θ.hom ≫ (pullback.fst (Inv.subschemeι ≫ f) α ≫ Inv.subschemeι) :=
        congrArg (θ.hom ≫ ·) heS
      _ = (θ.hom ≫ pullback.fst (Inv.subschemeι ≫ f) α) ≫ Inv.subschemeι :=
        (Category.assoc _ _ _).symm
      _ = (pullback.fst fI α ≫ eI.hom) ≫ Inv.subschemeι :=
        congrArg (· ≫ Inv.subschemeι) HB.isoPullback_hom_fst
      _ = pullback.fst fI α ≫ j :=
        (Category.assoc _ _ _).trans (congrArg (pullback.fst fI α ≫ ·) heI)
  have hG : e.hom ≫ Isel.subschemeι ≫ pullback.snd f α = pullback.snd fI α := by
    calc
      _ = θ.hom ≫ (eS.hom ≫ Isel.subschemeι ≫ pullback.snd f α) := by
        simp only [e,Iso.trans_hom,Category.assoc]
      _ = θ.hom ≫ pullback.snd (Inv.subschemeι ≫ f) α := congrArg (θ.hom ≫ ·) hGround
      _ = _ := HB.isoPullback_hom_snd
  refine ⟨e,he,hG,?_⟩
  calc
    _ = (e.hom ≫ Isel.subschemeι ≫ a) ≫ h := by simp only [Category.assoc]
    _ = (pullback.fst fI α ≫ j) ≫ h := congrArg (· ≫ h) he
    _ = pullback.fst fI α ≫ I.subschemeι :=
      (Category.assoc _ _ _).trans (congrArg (pullback.fst fI α ≫ ·) hj)

end
end BiranII.SelectedClosedLiftScalarComponent
