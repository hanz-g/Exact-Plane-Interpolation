import EPIActualAffineOpenSpecRingRead
/-! Compare ON THE SAME actual affine image two structural sections,
one pulled from an ambient open and one from a canonical closed
component open, via literal coefficients of the very same Spec map.
This is independent of coordinates, regularity or density. -/
noncomputable section
namespace EPI.ActualAffineOpenSpecRingRead
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
private theorem actual_Spec_comp_read
    {X : Scheme.{u}} {B L : CommRingCat.{u}} (b : Spec B ⟶ X) (k : B⟶L)
    (s : Spec L ⟶ X) (h : s=Spec.map k≫b) (A : X.Opens)
    (hb : (⊤ : (Spec B).Opens)≤b⁻¹ᵁ A)
    (hs : (⊤ : (Spec L).Opens)≤s⁻¹ᵁ A) (a : Γ(X,A)) :
    (Scheme.ΓSpecIso L).hom (s.appLE A ⊤ hs a) =
      k ((Scheme.ΓSpecIso B).hom (b.appLE A ⊤ hb a)) := by
  subst s
  let hk : (⊤ : (Spec L).Opens)≤(Spec.map k)⁻¹ᵁ (⊤ : (Spec B).Opens) := le_rfl
  have ht : (Spec.map k).appLE ⊤ ⊤ hk = (Spec.map k).appTop :=
    Scheme.Hom.appLE_eq_app (U := (⊤ : (Spec B).Opens)) (Spec.map k)
  have hR := Scheme.Hom.appLE_comp_appLE (Spec.map k) b A ⊤ ⊤ hb hk
  have hR' := (congrArg (b.appLE A ⊤ hb≫·) ht.symm).trans hR
  have hRead := ConcreteCategory.congr_hom hR' a
  have hNat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality k) (b.appLE A ⊤ hb a)
  exact (congrArg (Scheme.ΓSpecIso L).hom hRead.symm).trans hNat

theorem actual_Spec_common_open_structural_graph
    {W X : Scheme.{u}} (f : W ⟶ X) {B C L : CommRingCat.{u}}
    (s : Spec L ⟶ W) [IsOpenImmersion s]
    (A : X.Opens) (D : W.Opens)
    (hA : s.opensRange≤f⁻¹ᵁ A) (hD : s.opensRange≤D)
    (b : Spec B ⟶ X) (c : Spec C ⟶ W) (k : B⟶L) (q : C⟶L)
    (hb : (⊤ : (Spec B).Opens)≤b⁻¹ᵁ A) (hc : (⊤ : (Spec C).Opens)≤c⁻¹ᵁ D)
    (h₀ : s≫f=Spec.map k≫b) (h₁ : s=Spec.map q≫c)
    (a : Γ(X,A)) (g : Γ(W,D))
    (he : k ((Scheme.ΓSpecIso B).hom (b.appLE A ⊤ hb a)) =
      q ((Scheme.ΓSpecIso C).hom (c.appLE D ⊤ hc g))) :
    W.presheaf.map (homOfLE hA).op (f.app A a) =
      W.presheaf.map (homOfLE hD).op g := by
  let T := s.opensRange
  let hT : (⊤ : (Spec L).Opens)≤s⁻¹ᵁ T := s.preimage_opensRange.ge
  let E := actualAffineOpenSpecRead s T rfl hT
  have hPull : W.presheaf.map (homOfLE hA).op (f.app A a)=f.appLE A T hA a := by
    rw [f.app_eq_appLE]
    exact ConcreteCategory.congr_hom (f.appLE_map (le_rfl : f⁻¹ᵁ A≤f⁻¹ᵁ A) (homOfLE hA).op) a
  have hLeft : E (W.presheaf.map (homOfLE hA).op (f.app A a))=
      k ((Scheme.ΓSpecIso B).hom (b.appLE A ⊤ hb a)) := by
    rw [hPull]
    change (Scheme.ΓSpecIso L).hom (s.appLE T ⊤ hT (f.appLE A T hA a))=_
    have hComp := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE s f A T ⊤ hA hT) a
    exact (congrArg (Scheme.ΓSpecIso L).hom hComp).trans
      (actual_Spec_comp_read b k (s≫f) h₀ A hb _ a)
  have hRight : E (W.presheaf.map (homOfLE hD).op g)=
      q ((Scheme.ΓSpecIso C).hom (c.appLE D ⊤ hc g)) := by
    change (Scheme.ΓSpecIso L).hom (s.appLE T ⊤ hT (W.presheaf.map (homOfLE hD).op g))=_
    have hMap := ConcreteCategory.congr_hom (s.map_appLE hT (homOfLE hD).op) g
    exact (congrArg (Scheme.ΓSpecIso L).hom hMap).trans
      (actual_Spec_comp_read c q s h₁ D hc _ g)
  exact E.injective (hLeft.trans (he.trans hRight.symm))

end EPI.ActualAffineOpenSpecRingRead
