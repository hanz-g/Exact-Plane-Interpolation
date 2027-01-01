import BiranIIClosedSubschemeActualAffineRestrictionMap
import BiranIIClosedUnionAffineEqualizer

/-! The native section equalizer of two actual closed subschemes on
one and the same ambient affine open. Every arrow is the actual Scheme
appLE of the corresponding closed inclusion. This is the coefficient
statement needed on each genuine common line frame. -/
namespace BiranII.ClosedSubschemeAffineSectionEqualizer
open AlgebraicGeometry CategoryTheory Opposite
open BiranII.ClosedSubschemeActualAffineRestrictionMap BiranII.ClosedUnionAffineEqualizer
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

abbrev ClosedSections {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    CommRingCat.{u} := Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.val)

def closedNativeRestriction {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (U : X.affineOpens) : ClosedSections I U ⟶ ClosedSections J U :=
  let r := Scheme.IdealSheafData.inclusion h
  let V := I.subschemeι ⁻¹ᵁ U.val
  let W := J.subschemeι ⁻¹ᵁ U.val
  r.appLE V W (le_of_eq ((congrArg (fun f : J.subscheme ⟶ X => f ⁻¹ᵁ U.val)
    (Scheme.IdealSheafData.inclusion_subschemeι h)).symm))

private theorem isoNativeRestriction_apply
    {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (U : X.affineOpens) (x : ClosedSections I U) :
    (J.subschemeObjIso U).hom (closedNativeRestriction h U x) =
      (Ideal.Quotient.factor (h U)) ((I.subschemeObjIso U).hom x) := by
  obtain ⟨_hp,he⟩ := actual_closed_inclusion_appLE_is_quotient_factor I J h U
  let e := I.subschemeObjIso U
  have hx : e.inv (e.hom x) = x := ConcreteCategory.congr_hom e.hom_inv_id x
  have he' : e.inv ≫ closedNativeRestriction h U ≫ (J.subschemeObjIso U).hom =
      CommRingCat.ofHom (Ideal.Quotient.factor (h U)) := he
  have H := ConcreteCategory.congr_hom he' (e.hom x)
  change (J.subschemeObjIso U).hom (closedNativeRestriction h U (e.inv (e.hom x))) =
    (Ideal.Quotient.factor (h U)) (e.hom x) at H
  exact (congrArg (fun z : ClosedSections I U => (J.subschemeObjIso U).hom (closedNativeRestriction h U z))
    hx.symm).trans H

theorem actual_closed_subschemes_affine_section_equalizer
    {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.affineOpens) :
    let a : ClosedSections (I ⊓ J) U ⟶ ClosedSections I U := closedNativeRestriction (show I ⊓ J ≤ I from inf_le_left) U
    let b : ClosedSections (I ⊓ J) U ⟶ ClosedSections J U := closedNativeRestriction (show I ⊓ J ≤ J from inf_le_right) U
    let c : ClosedSections I U ⟶ ClosedSections (I ⊔ J) U := closedNativeRestriction (show I ≤ I ⊔ J from le_sup_left) U
    let d : ClosedSections J U ⟶ ClosedSections (I ⊔ J) U := closedNativeRestriction (show J ≤ I ⊔ J from le_sup_right) U
    Function.Injective (fun x => (a x,b x)) ∧
      ∀ (x : ClosedSections I U) (y : ClosedSections J U),
        c x = d y ↔ ∃ z : ClosedSections (I ⊓ J) U, a z = x ∧ b z = y := by
  intro a b c d
  let ei := I.subschemeObjIso U
  let ej := J.subschemeObjIso U
  let ek := (I ⊓ J).subschemeObjIso U
  let el := (I ⊔ J).subschemeObjIso U
  let qa : Γ(X,U.val) ⧸ (I.ideal U ⊓ J.ideal U) →+* (Γ(X,U.val) ⧸ I.ideal U) :=
    Ideal.Quotient.factor inf_le_left
  let qb : Γ(X,U.val) ⧸ (I.ideal U ⊓ J.ideal U) →+* (Γ(X,U.val) ⧸ J.ideal U) :=
    Ideal.Quotient.factor inf_le_right
  let qc : Γ(X,U.val) ⧸ I.ideal U →+* (Γ(X,U.val) ⧸ (I.ideal U ⊔ J.ideal U)) :=
    Ideal.Quotient.factor le_sup_left
  let qd : Γ(X,U.val) ⧸ J.ideal U →+* (Γ(X,U.val) ⧸ (I.ideal U ⊔ J.ideal U)) :=
    Ideal.Quotient.factor le_sup_right
  have hA (z : ClosedSections (I ⊓ J) U) : ei.hom (a z) = qa (ek.hom z) :=
    isoNativeRestriction_apply (show I ⊓ J ≤ I from inf_le_left) U z
  have hB (z : ClosedSections (I ⊓ J) U) : ej.hom (b z) = qb (ek.hom z) :=
    isoNativeRestriction_apply (show I ⊓ J ≤ J from inf_le_right) U z
  have hC (z : ClosedSections I U) : el.hom (c z) = qc (ei.hom z) :=
    isoNativeRestriction_apply (show I ≤ I ⊔ J from le_sup_left) U z
  have hD (z : ClosedSections J U) : el.hom (d z) = qd (ej.hom z) :=
    isoNativeRestriction_apply (show J ≤ I ⊔ J from le_sup_right) U z
  have HQ := closed_union_quotient_pair (I.ideal U) (J.ideal U)
  have Hi := (ConcreteCategory.bijective_of_isIso ei.hom).1
  have Hj := (ConcreteCategory.bijective_of_isIso ej.hom).1
  have Hk := (ConcreteCategory.bijective_of_isIso ek.hom).1
  have Hl := (ConcreteCategory.bijective_of_isIso el.hom).1
  constructor
  · intro x y hxy
    apply Hk
    apply HQ.1
    exact Prod.ext ((hA x).symm.trans ((congrArg (fun p : ClosedSections I U × ClosedSections J U => ei.hom p.1) hxy).trans (hA y)))
      ((hB x).symm.trans ((congrArg (fun p : ClosedSections I U × ClosedSections J U => ej.hom p.2) hxy).trans (hB y)))
  · intro x y
    constructor
    · intro h
      have hxy : qc (ei.hom x) = qd (ej.hom y) :=
        (hC x).symm.trans ((congrArg (fun z : ClosedSections (I ⊔ J) U => el.hom z) h).trans (hD y))
      obtain ⟨z,ha,hb⟩ := (HQ.2 (ei.hom x) (ej.hom y)).mp hxy
      let z' : ClosedSections (I ⊓ J) U := ek.inv z
      have hz : ek.hom z' = z := ConcreteCategory.congr_hom ek.inv_hom_id z
      exact ⟨z', Hi ((hA z').trans ((congrArg (fun z => qa z) hz).trans ha)),
        Hj ((hB z').trans ((congrArg (fun z => qb z) hz).trans hb))⟩
    · rintro ⟨z,ha,hb⟩
      have hqa : qa (ek.hom z) = ei.hom x :=
        (hA z).symm.trans (congrArg (fun s : ClosedSections I U => ei.hom s) ha)
      have hqb : qb (ek.hom z) = ej.hom y :=
        (hB z).symm.trans (congrArg (fun s : ClosedSections J U => ej.hom s) hb)
      have H := (HQ.2 (ei.hom x) (ej.hom y)).mpr ⟨ek.hom z,hqa,hqb⟩
      exact Hl ((hC x).trans (H.trans (hD y).symm))

end
end BiranII.ClosedSubschemeAffineSectionEqualizer
