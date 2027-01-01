import EPIExtensionRow

/-! Realizing a given sequence after a twist. Only the first map needs
a new injectivity check when applying a right exact functor. -/
namespace EPI.ExtRow
open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D] {A B : C}

theorem map_short_of_mono (R : ExtRow A B) (G : C ⥤ D)
    [G.PreservesZeroMorphisms] [PreservesFiniteColimits G] (h : Mono (G.map R.i)) :
    (R.sc.map G).ShortExact := by
  exact ShortComplex.ShortExact.mk'
    (R.short.exact.map_of_epi_of_preservesCokernel G R.short.epi_g inferInstance) h
    (inferInstanceAs (Epi (G.map R.p)))

variable (F : C ≌ D) (S : ShortComplex D)
    (a : S.X₁ ≅ F.functor.obj A) (b : S.X₃ ≅ F.functor.obj B)

theorem untwist (h : S.ShortExact) :
    ∃ (R : ExtRow A B) (e : S.X₂ ≅ F.functor.obj R.E),
      S.f ≫ e.hom = a.hom ≫ F.functor.map R.i ∧
      e.hom ≫ F.functor.map R.p = S.g ≫ b.hom := by
  let E := F.inverse.obj S.X₂
  let e : S.X₂ ≅ F.functor.obj E := (F.counitIso.app S.X₂).symm
  let i : A ⟶ E := F.functor.preimage (a.inv ≫ S.f ≫ e.hom)
  let p : E ⟶ B := F.functor.preimage (e.inv ≫ S.g ≫ b.hom)
  have hi : S.f ≫ e.hom = a.hom ≫ F.functor.map i := by
    unfold i
    rw [Functor.map_preimage,a.hom_inv_id_assoc]
  have hp : e.hom ≫ F.functor.map p = S.g ≫ b.hom := by
    unfold p
    rw [Functor.map_preimage,e.hom_inv_id_assoc]
  have w : i ≫ p = 0 := by
    apply F.functor.map_injective
    rw [Functor.map_comp,Functor.map_zero]
    apply (cancel_epi a.hom).mp
    rw [← Category.assoc,← hi,Category.assoc,hp,S.zero_assoc,zero_comp,comp_zero]
  let T := ShortComplex.mk i p w
  let u : S ≅ T.map F.functor := ShortComplex.isoMk a e b hi.symm hp
  have k := ShortComplex.shortExact_of_iso u h
  have k₀ : T.ShortExact := ShortComplex.ShortExact.mk'
    ((T.exact_map_iff_of_faithful F.functor).mp k.exact)
    (F.functor.mono_of_mono_map k.mono_f)
    (F.functor.epi_of_epi_map k.epi_g)
  exact ⟨⟨E,i,p,w,k₀⟩,e,hi,hp⟩

end
end EPI.ExtRow
