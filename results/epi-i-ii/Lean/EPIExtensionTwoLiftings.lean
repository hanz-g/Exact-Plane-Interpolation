import EPIExtensionRow

/-! Composing two lift problems. Before restricting to a divisor the forgotten
coefficient contributes exactly the kernel of the coefficient quotient. -/
namespace EPI.ExtRow
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u v' u'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {A Q K U : C} (D : ExtRow A Q) (T : ExtRow K U) (b : U ⟶ Q)

def forgetLift : pullback D.p (T.p ≫ b) ⟶ (pullback D.p b) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ T.p)
    (by rw [pullback.condition,Category.assoc])

@[simp,reassoc] theorem forget_fst :
    D.forgetLift T b ≫ pullback.fst D.p b = pullback.fst D.p (T.p ≫ b) :=
  pullback.lift_fst _ _ _

@[simp,reassoc] theorem forget_p :
    D.forgetLift T b ≫ (pullback.snd D.p b) = pullback.snd D.p (T.p ≫ b) ≫ T.p :=
  pullback.lift_snd _ _ _

@[simp,reassoc] theorem forget_i :
    D.into (T.p ≫ b) ≫ D.forgetLift T b = D.into b := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc,forget_fst]
    exact (D.into_fst _).trans (D.into_fst _).symm
  · rw [Category.assoc,forget_p,into_snd_assoc,zero_comp,into_snd]

instance : Epi (D.forgetLift T b) := by
  let x := pullback.fst (pullback.snd D.p b) T.p
  let y := pullback.snd (pullback.snd D.p b) T.p
  have h : x ≫ (pullback.snd D.p b) = y ≫ T.p := pullback.condition
  have q : (x ≫ pullback.fst D.p b) ≫ D.p = y ≫ T.p ≫ b := by
    rw [Category.assoc,pullback.condition,← Category.assoc,h,Category.assoc]
  let l := pullback.lift _ _ q
  have e : l ≫ D.forgetLift T b = x := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc,forget_fst]
      exact pullback.lift_fst _ _ q
    · rw [Category.assoc,forget_p,← Category.assoc]
      exact (congrArg (· ≫ T.p) (pullback.lift_snd _ _ q)).trans h.symm
  exact epi_of_epi_fac e

def discarded : K ⟶ pullback D.p (T.p ≫ b) :=
  pullback.lift 0 T.i (by rw [zero_comp,← Category.assoc,T.w,zero_comp])

@[simp,reassoc] theorem discard_fst :
    D.discarded T b ≫ pullback.fst D.p (T.p ≫ b) = 0 := pullback.lift_fst _ _ _
@[simp,reassoc] theorem discard_p :
    D.discarded T b ≫ pullback.snd D.p (T.p ≫ b) = T.i := pullback.lift_snd _ _ _

instance : Mono (D.discarded T b) := mono_of_mono_fac (D.discard_p T b)

theorem discard_forget : D.discarded T b ≫ D.forgetLift T b = 0 := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc,forget_fst,discard_fst,zero_comp]
  · rw [Category.assoc,forget_p,← Category.assoc,discard_p,T.w,zero_comp]

def forgotten : ExtRow K (pullback D.p b) where
  E := pullback D.p (T.p ≫ b)
  i := D.discarded T b
  p := D.forgetLift T b
  w := D.discard_forget T b
  short := by
    refine ShortComplex.ShortExact.mk' ?_ (mono_of_mono_fac (D.discard_p T b))
      (inferInstanceAs (Epi (D.forgetLift T b)))
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' _ (D.discard_forget T b) ?_
    intro W k h
    have e : (k ≫ pullback.snd D.p (T.p ≫ b)) ≫ T.p = 0 := by
      rw [Category.assoc,← forget_p,← Category.assoc,h,zero_comp]
    obtain ⟨l,hl⟩ := KernelFork.IsLimit.lift' T.short.fIsKernel _ e
    refine ⟨l,pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc,discard_fst,comp_zero,← D.forget_fst T b,← Category.assoc,h,zero_comp]
    · rw [Category.assoc,discard_p]
      exact hl

theorem iso_quotient {B : Type u'} [Category.{v'} B] [Abelian B]
    (G : C ⥤ B) [G.PreservesZeroMorphisms] [PreservesFiniteColimits G]
    (h : G.map D.i = 0) : IsIso (G.map D.p) := by
  have : Mono (G.map D.p) :=
    (D.short.exact.map_of_epi_of_preservesCokernel G D.short.epi_g inferInstance).mono_g h
  exact isIso_of_mono_of_epi _

end
end EPI.ExtRow
