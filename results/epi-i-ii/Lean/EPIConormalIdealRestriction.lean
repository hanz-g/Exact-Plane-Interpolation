import EPISectionFirstOrderRestriction
import EPIConormalFromSection

/-! Compare a prescribed extension using the ideal itself. The map on
the left is induced by the parameter, the map on the right is the
central coefficient of the equation. -/
namespace EPI.ActualNormalConnecting.LineExtension
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ExtRow
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y : Scheme.{u}} {A U : X.Modules} {ε : Γ(X, ⊤)}
  (T : Thickening ε U) (D : ExtRow A A) (b : U ⟶ A) (g : Y ⟶ X)
  (L : InvertibleSheaf Y) (r : (pullback g).obj A ≅ L.obj.dual)

abbrev back (g : Y ⟶ X) (L : InvertibleSheaf Y) :
    (twist L).obj L.obj ≅ (pullback g).obj (unitLine X) :=
  (trivialization L).symm ≪≫ (pullbackObjUnitIso g).symm

def FromIdeal (R : Rows L) : Prop :=
  ∃ e : (pullback g).obj (D.along b).E ≅ (twist L).obj R.E,
    (pullback g).map (D.along b).i ≫ e.hom =
      (r.hom ≫ (unitor L).inv) ≫ (twist L).map R.i ∧
    e.hom ≫ (twist L).map R.p ≫ (back g L).hom ≫ (pullback g).map T.p =
      (pullback g).map (D.along b).p

abbrev forget :=
  (pullback g).map (D.forgetLift T.row b)

theorem forget_left :
    (pullback g).map (D.along (T.p ≫ b)).i ≫ forget T D b g =
      (pullback g).map (D.along b).i :=
  ((pullback g).map_comp (D.into (T.row.p ≫ b)) (D.forgetLift T.row b)).symm.trans
    (congrArg (pullback g).map (D.forget_i T.row b))

theorem forget_right :
    forget T D b g ≫ (pullback g).map (D.along b).p =
      (pullback g).map (D.along (T.p ≫ b)).p ≫ (pullback g).map T.p :=
  ((pullback g).map_comp (D.forgetLift T.row b) (D.along b).p).symm.trans
    ((congrArg (pullback g).map (D.forget_p T.row b)).trans
      ((pullback g).map_comp _ _))

variable (hD : globalSectionsSmul D.E ε = D.p ≫ D.i)
  (hg : g.appTop ε = 0) (hb : (pullback g).map b = 0)

include hg in
theorem ideal_class (R : Rows L) (h : FromIdeal T D b g L r R) :
    reduced D (T.p ≫ b) g L r.hom = value L R := by
  obtain ⟨e,hi,hp⟩ := h
  let f : (pullback g).obj (D.along (T.p ≫ b)).E ⟶ (pullback g).obj (D.along b).E :=
    forget T D b g
  have hc : IsIso ((pullback g).map T.p) := T.coefficient g hg
  refine comparison D (T.p ≫ b) g L r.hom R (f ≫ e.hom) ?_ ?_
  · rw [← Category.assoc]
    exact (congrArg (· ≫ e.hom) (forget_left T D b g)).trans hi
  · apply (cancel_mono ((back g L).hom ≫ (pullback g).map T.p)).mp
    have eq : quotientArrow g L = (back g L).inv := rfl
    rw [Category.assoc,Category.assoc,Category.assoc,hp,eq,Iso.inv_hom_id_assoc]
    exact forget_right T D b g

include hD hg hb in
theorem from_ideal :
    ∃ R : Rows L, FromIdeal T D b g L r R ∧
      reduced D (T.p ≫ b) g L r.hom = value L R := by
  obtain ⟨R,⟨e,hi,hp⟩,hc⟩ := from_pullback D (T.p ≫ b) g L r
  let f : (pullback g).obj (D.along (T.p ≫ b)).E ⟶ (pullback g).obj (D.along b).E :=
    forget T D b g
  have hf : IsIso f := (T.iff_zero D hD b g hg).mpr hb
  refine ⟨R,⟨(asIso f).symm ≪≫ e,?_,?_⟩,hc⟩
  · change _ ≫ inv f ≫ e.hom = _
    have hl : (pullback g).map (D.along (T.p ≫ b)).i ≫ f =
        (pullback g).map (D.along b).i := forget_left T D b g
    rw [← hl,Category.assoc,IsIso.hom_inv_id_assoc,hi]
  · change (inv f ≫ e.hom) ≫ _ = _
    apply (cancel_epi f).mp
    have eq : quotientArrow g L = (back g L).inv := rfl
    rw [Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc,hp,eq,
      Category.assoc,Iso.inv_hom_id_assoc]
    exact (forget_right T D b g).symm

end
end EPI.ActualNormalConnecting.LineExtension
