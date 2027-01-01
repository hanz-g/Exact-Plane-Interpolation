import EPIExtensionRow

/-! Relabel a middle term through a fully faithful functor while retaining
the prescribed identification and both original end maps. -/
namespace EPI.ExtRow
open CategoryTheory
set_option autoImplicit false
noncomputable section
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C] {A B M : C}
  {D : Type u'} [Category.{v'} D] (F : C ⥤ D) [F.Full] [F.Faithful]

theorem middle (R : ExtRow A B) (e : F.obj M ≅ F.obj R.E) :
    ∃ (i : A ⟶ M) (p : M ⟶ B) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact ∧
      F.map i ≫ e.hom = F.map R.i ∧ e.hom ≫ F.map R.p = F.map p := by
  let a := F.preimageIso e
  have ha : F.map a.hom = e.hom := F.map_preimage e.hom
  have hb : F.map a.inv = e.inv := F.map_preimage e.inv
  let i := R.i ≫ a.inv
  let p := a.hom ≫ R.p
  have w : i ≫ p = 0 := by unfold i p; rw [Category.assoc,a.inv_hom_id_assoc,R.w]
  let S := ShortComplex.mk i p w
  have α : i ≫ a.hom = R.i := by unfold i; rw [Category.assoc,a.inv_hom_id,Category.comp_id]
  let k : S ≅ R.sc := ShortComplex.isoMk (Iso.refl A) a (Iso.refl B)
    (by exact (Category.id_comp R.i).trans α.symm) (Category.comp_id p).symm
  refine ⟨i,p,w,ShortComplex.shortExact_of_iso k.symm R.short,?_,?_⟩
  · unfold i
    rw [F.map_comp,hb,Category.assoc,e.inv_hom_id,Category.comp_id]
  · unfold p
    rw [F.map_comp,ha]

end
end EPI.ExtRow
