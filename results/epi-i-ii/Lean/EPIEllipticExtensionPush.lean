import EPIExtensionRow

/-! Push an extension along a section of a second line. -/
namespace EPI.ExtRow
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {A B M N : C}
variable (R : ExtRow A B) (s : A ⟶ M)


def pushProjection : pushout R.i s ⟶ B :=
  pushout.desc R.p 0 (R.w.trans comp_zero.symm)

@[reassoc] theorem left_push : pushout.inl R.i s ≫ R.pushProjection s = R.p :=
  pushout.inl_desc _ _ _

@[reassoc] theorem right_push : pushout.inr R.i s ≫ R.pushProjection s = 0 :=
  pushout.inr_desc _ _ _

instance : Epi (R.pushProjection s) := epi_of_epi_fac (R.left_push s)

def push : ExtRow M B where
  E := pushout R.i s
  i := pushout.inr R.i s
  p := R.pushProjection s
  w := R.right_push s
  short := by
    refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (pushout.inr R.i s)))
      (inferInstanceAs (Epi (R.pushProjection s)))
    apply ShortComplex.exact_of_g_is_cokernel
    refine CokernelCofork.IsColimit.ofπ' (R.pushProjection s) (R.right_push s) ?_
    intro W k h
    have e : R.i ≫ pushout.inl R.i s ≫ k = 0 := by
      rw [← Category.assoc,pushout.condition,Category.assoc,h,comp_zero]
    obtain ⟨l,hl⟩ := CokernelCofork.IsColimit.desc' R.short.gIsCokernel _ e
    change R.p ≫ l = pushout.inl R.i s ≫ k at hl
    exact ⟨l,pushout.hom_ext (by rw [← Category.assoc,left_push,hl])
      (by rw [← Category.assoc,right_push,zero_comp,h])⟩

end
end EPI.ExtRow
