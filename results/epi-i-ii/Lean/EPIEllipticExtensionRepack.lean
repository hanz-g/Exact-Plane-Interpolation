import EPIEllipticExtensionPush

/-! Transport a short exact row to chosen models of its first two terms, fixing its quotient. -/
namespace EPI.ExtRow
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {A B M N : C}
variable (R : ExtRow A B) (s : A ⟶ M)


def repack (D : ShortComplex C) (h : D.ShortExact) (a : A ≅ D.X₁) (b : D.X₂ ≅ M) :
    ExtRow A D.X₃ where
  E := M
  i := a.hom ≫ D.f ≫ b.hom
  p := b.inv ≫ D.g
  w := by simp only [Category.assoc,b.hom_inv_id_assoc,D.zero,comp_zero]
  short := by
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk a.symm b (Iso.refl _) ?_ ?_) h
    · change a.inv ≫ a.hom ≫ D.f ≫ b.hom = D.f ≫ b.hom
      rw [a.inv_hom_id_assoc]
    change b.hom ≫ b.inv ≫ D.g = D.g ≫ 𝟙 _
    rw [b.hom_inv_id_assoc,Category.comp_id]

end
end EPI.ExtRow
