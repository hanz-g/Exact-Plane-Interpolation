import EPIEllipticExtensionPush

/-! Only the vanishing of the class pushed to the auxiliary line is needed in order to extend a section. -/
namespace EPI.ExtRow
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {A B M N : C}
variable (R : ExtRow A B) (s : A ⟶ M)


theorem retract_of_lift (a : B ⟶ R.E) (h : a ≫ R.p = 𝟙 _) :
    ∃ b : R.E ⟶ A, R.i ≫ b = 𝟙 _ := by
  obtain ⟨b,w⟩ := KernelFork.IsLimit.lift' R.short.fIsKernel (𝟙 _ - R.p ≫ a)
    (show (𝟙 _ - R.p ≫ a) ≫ R.p = 0 by
      rw [Preadditive.sub_comp,Category.assoc,h,Category.comp_id,Category.id_comp,sub_self])
  change b ≫ R.i = 𝟙 _ - R.p ≫ a at w
  refine ⟨b,(cancel_mono R.i).mp ?_⟩
  rw [Category.assoc,w,Preadditive.comp_sub,← Category.assoc,R.w,zero_comp,
    sub_zero,Category.id_comp,Category.comp_id]

theorem extend_by_lift (h : ∃ a : B ⟶ (R.push s).E, a ≫ (R.push s).p = 𝟙 _) :
    ∃ b : R.E ⟶ M, R.i ≫ b = s := by
  obtain ⟨a,k⟩ := h
  obtain ⟨b,w⟩ := (R.push s).retract_of_lift a k
  change pushout R.i s ⟶ M at b
  change pushout.inr R.i s ≫ b = 𝟙 _ at w
  exact ⟨pushout.inl _ _ ≫ b, by rw [← Category.assoc,pushout.condition,Category.assoc,w,
    Category.comp_id]⟩

end
end EPI.ExtRow
