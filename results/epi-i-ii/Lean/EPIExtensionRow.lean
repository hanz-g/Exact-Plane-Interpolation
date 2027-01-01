import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Extensions with *fixed* end objects. Pulling a short exact sequence
back along the right-hand map, including the comparison of middle terms. -/
namespace EPI
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] {A B Q : C}

structure ExtRow (A B : C) where
  E : C
  i : A ⟶ E
  p : E ⟶ B
  w : i ≫ p = 0
  short : (ShortComplex.mk i p w).ShortExact

namespace ExtRow
variable (D : ExtRow A Q) (R S : ExtRow A B)
abbrev sc := ShortComplex.mk R.i R.p R.w
instance : Mono R.i := R.short.mono_f
instance : Epi R.p := R.short.epi_g

/-- Equivalence fixes the given inclusion and quotient map, including their signs. -/
def Same : Prop := ∃ e : R.E ≅ S.E, R.i ≫ e.hom = S.i ∧ e.hom ≫ S.p = R.p

theorem same_of_map (m : R.E ⟶ S.E) (h : R.i ≫ m = S.i) (g : m ≫ S.p = R.p) :
    R.Same S := by
  let φ : R.sc ⟶ S.sc := ShortComplex.homMk (𝟙 A) m (𝟙 B)
    ((Category.id_comp _).trans h.symm) (g.trans (Category.comp_id _).symm)
  have : IsIso φ.τ₁ := inferInstanceAs (IsIso (𝟙 A))
  have : IsIso φ.τ₃ := inferInstanceAs (IsIso (𝟙 B))
  have : IsIso m := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ R.short S.short
  exact ⟨asIso m,h,g⟩

theorem Same.symm {R S : ExtRow A B} (h : R.Same S) : S.Same R := by
  obtain ⟨e,a,b⟩ := h
  exact ⟨e.symm,by rw [← a,Iso.symm_hom,Category.assoc,e.hom_inv_id,Category.comp_id],
    by rw [← b,Iso.symm_hom,e.inv_hom_id_assoc]⟩

theorem Same.trans {R S T : ExtRow A B} (h : R.Same S) (g : S.Same T) : R.Same T := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨f,c,d⟩ := g
  exact ⟨e.trans f,by rw [Iso.trans_hom,← Category.assoc,a,c],
    by rw [Iso.trans_hom,Category.assoc,d,b]⟩

variable (b : B ⟶ Q)

def into : A ⟶ pullback D.p b :=
  pullback.lift D.i 0 (D.w.trans zero_comp.symm)

@[simp,reassoc] theorem into_fst : D.into b ≫ pullback.fst D.p b = D.i :=
  pullback.lift_fst _ _ _

@[simp,reassoc] theorem into_snd : D.into b ≫ pullback.snd D.p b = 0 :=
  pullback.lift_snd _ _ _

instance : Mono (D.into b) :=
  mono_of_mono_fac (D.into_fst b)

def along : ExtRow A B where
  E := pullback D.p b
  i := D.into b
  p := pullback.snd D.p b
  w := D.into_snd b
  short := by
    refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (D.into b)))
      (inferInstanceAs (Epi (pullback.snd D.p b)))
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' (D.into b) (D.into_snd b) ?_
    intro W k h
    have e : (k ≫ pullback.fst D.p b) ≫ D.p = 0 := by
      rw [Category.assoc,pullback.condition,← Category.assoc,h,zero_comp]
    obtain ⟨l,hl⟩ := KernelFork.IsLimit.lift' D.short.fIsKernel _ e
    change l ≫ D.i = k ≫ pullback.fst D.p b at hl
    exact ⟨l,pullback.hom_ext (by rw [Category.assoc,D.into_fst,hl])
      (by rw [Category.assoc,D.into_snd,comp_zero,h])⟩

/-- Any comparison over the given map on right-hand objects exhibits the pullback. -/
theorem same_along (m : R.E ⟶ D.E) (h : R.i ≫ m = D.i) (g : m ≫ D.p = R.p ≫ b) :
    R.Same (D.along b) := by
  apply same_of_map _ _ (pullback.lift m R.p g)
  · change R.i ≫ _ = D.into b
    apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,h,D.into_fst]
    · rw [Category.assoc,pullback.lift_snd,R.w,D.into_snd]
  · exact pullback.lift_snd _ _ _

theorem compare [Injective D.E] :
    ∃ (m : R.E ⟶ D.E) (a : B ⟶ Q), R.i ≫ m = D.i ∧ m ≫ D.p = R.p ≫ a := by
  let m := Injective.factorThru D.i R.i
  have h : R.i ≫ m = D.i := Injective.comp_factorThru _ _
  obtain ⟨a,ha⟩ := CokernelCofork.IsColimit.desc' R.short.gIsCokernel (m ≫ D.p)
    (show R.i ≫ m ≫ D.p = 0 by rw [← Category.assoc,h,D.w])
  exact ⟨m,a,h,ha.symm⟩

def quotientRow (A : C) [EnoughInjectives C] :
    ExtRow A (cokernel (Injective.ι A)) where
  E := Injective.under A
  i := Injective.ι A
  p := cokernel.π _
  w := cokernel.condition _
  short := by
    refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (Injective.ι A)))
      (inferInstanceAs (Epi (cokernel.π (Injective.ι A))))
    exact ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)

end ExtRow
end
end EPI
