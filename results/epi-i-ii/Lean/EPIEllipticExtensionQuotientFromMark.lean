import EPIExtensionRow

/-! A comparison on the marked subline already induces the comparison on possibly different quotients. -/
namespace EPI.ExtRow
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {A B M : C}


theorem descend_mark (R : ExtRow A B) (S : ExtRow A M)
    (g : R.E ⟶ S.E) (l : R.i ≫ g = S.i) : ∃ f : B ⟶ M, R.p ≫ f = g ≫ S.p := by
  obtain ⟨f,q⟩ := CokernelCofork.IsColimit.desc' R.short.gIsCokernel (g ≫ S.p)
    (show R.i ≫ g ≫ S.p = 0 by rw [← Category.assoc,l]; exact S.w)
  exact ⟨f,q⟩

theorem quotient_from_mark (R : ExtRow A B) (S : ExtRow A M)
    (g : R.E ≅ S.E) (l : R.i ≫ g.hom = S.i) :
    ∃! f : B ≅ M, g.hom ≫ S.p = R.p ≫ f.hom := by
  obtain ⟨a,t⟩ := descend_mark R S g.hom l
  obtain ⟨b,u⟩ := descend_mark S R g.inv (by rw [← l,Category.assoc,g.hom_inv_id,Category.comp_id])
  have ab : a ≫ b = 𝟙 _ := by
    apply (cancel_epi R.p).mp
    rw [← Category.assoc,t,Category.assoc,u,g.hom_inv_id_assoc,Category.comp_id]
  have ba : b ≫ a = 𝟙 _ := by
    apply (cancel_epi S.p).mp
    rw [← Category.assoc,u,Category.assoc,t,g.inv_hom_id_assoc,Category.comp_id]
  exact ⟨⟨a,b,ab,ba⟩,t.symm,fun e v => Iso.ext ((cancel_epi R.p).mp (v.symm.trans t.symm))⟩

end
end EPI.ExtRow
