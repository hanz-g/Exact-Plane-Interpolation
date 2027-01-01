import EPIEllipticExtensionPushSplit

/-! The auxiliary projection identifies the middle term with a pullback along a single nonzero map to the quotient at the point. -/
namespace EPI.ExtRow
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {A B M N : C}
variable (R : ExtRow A B) (s : A ⟶ M)


theorem elementary (T : ExtRow A N) (l : R.E ⟶ T.E) (u : R.i ≫ l = T.i)
    (h : ¬ ∃ f : B ⟶ R.E, f ≫ R.p = 𝟙 _) :
    ∃! a : B ⟶ N, a ≠ 0 ∧ l ≫ T.p = R.p ≫ a ∧ R.Same (T.along a) := by
  obtain ⟨a,e⟩ := CokernelCofork.IsColimit.desc' R.short.gIsCokernel (l ≫ T.p)
    (show R.i ≫ l ≫ T.p = 0 by rw [← Category.assoc,u,T.w])
  change R.p ≫ a = l ≫ T.p at e
  refine ⟨a,⟨?_,e.symm,same_along T R a l u e.symm⟩,
    fun g v => (cancel_epi R.p).mp (v.2.1.symm.trans e.symm)⟩
  intro z
  rw [z,comp_zero] at e
  obtain ⟨b,w⟩ := KernelFork.IsLimit.lift' T.short.fIsKernel l e.symm
  change b ≫ T.i = l at w
  have k : R.i ≫ b = 𝟙 _ := (cancel_mono T.i).mp
    (by rw [Category.assoc,w,u,Category.id_comp])
  obtain ⟨f,p⟩ := CokernelCofork.IsColimit.desc' R.short.gIsCokernel (𝟙 _ - b ≫ R.i)
    (show R.i ≫ (𝟙 _ - b ≫ R.i) = 0 by
      rw [Preadditive.comp_sub,← Category.assoc,k,Category.comp_id,Category.id_comp,sub_self])
  change R.p ≫ f = 𝟙 _ - b ≫ R.i at p
  exact h ⟨f,(cancel_epi R.p).mp (by rw [← Category.assoc,p,Preadditive.sub_comp,
    Category.assoc,R.w,comp_zero,sub_zero,Category.id_comp,Category.comp_id])⟩

end
end EPI.ExtRow
