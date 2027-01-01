import EPIPaperICommonSymmetricTwoArrows
import EPIChangeOfCartierTwist

/-! Moving a line of degree one by the projected kernel on the ideal twist -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
attribute [local instance] openAlgebra
open Filter
variable (P : J.IsEffectiveCartier)
open Hartogs
variable {Y : Scheme.{u}} (g : Y ⟶ X)

section
/-! Turn sections on V twisted by the ideal of Q into arrows from O(Q), with no change of trivialization -/
include P in
theorem twist_equiv : (tensorRight J.sheaf).IsEquivalence := by
  rw [← P.toInvertibleSheaf_obj,← P.toInvertibleSheaf.tensorRightDualEquivalence_inverse]
  infer_instance

def asTwisted (j : (withPole P).obj ⟶ V) : 𝟙_ X.Modules ⟶ V ⊗ J.sheaf :=
  (poleDuality P).inv ≫ j ▷ J.sheaf

def fromTwisted (s : 𝟙_ X.Modules ⟶ V ⊗ J.sheaf) : (withPole P).obj ⟶ V :=
  let _ := twist_equiv P
  (tensorRight J.sheaf).preimage ((poleDuality P).hom ≫ s)

theorem recovers_twisted (s : 𝟙_ X.Modules ⟶ V ⊗ J.sheaf) :
    asTwisted P (fromTwisted P s) = s := by
  let _ := twist_equiv P
  change (poleDuality P).inv ≫ (tensorRight J.sheaf).map
    ((tensorRight J.sheaf).preimage ((poleDuality P).hom ≫ s)) = s
  rw [Functor.map_preimage,Iso.inv_hom_id_assoc]

theorem include_twisted (j : (withPole P).obj ⟶ V) :
    asTwisted P j ≫ includeIdeal V J = canonicalPole P ≫ j := by
  rw [asTwisted,canonicalPole,Category.assoc,Category.assoc]
  simp only [includeIdeal,Category.assoc]
  erw [← whisker_exchange_assoc j J.sheafι,rightUnitor_naturality j]
end

section
/-! The two expressions for the projected jet agree off the pole -/
theorem invertible_away (r : J.comap g = ⊤) :
    IsIso ((Scheme.Modules.pullback g).map (canonicalPole P)) := by
  let F := Scheme.Modules.pullback g
  let N := F.obj (withPole P).obj
  let I : Y.IdealSheafData := ⊤
  obtain ⟨e,w⟩ := twist_iso g (H:=J) (C:=I) (N:=N) (M:=(withPole P).obj)
    (Iso.refl N) r P (isEffectiveCartier_top Y)
  have a : IsIso (includeIdeal N I) := by
    have : IsIso I.sheafι := inferInstanceAs (IsIso (⊤ : Y.IdealSheafData).sheafι)
    have : IsIso (N ◁ I.sheafι) := (tensorLeft N).map_isIso I.sheafι
    unfold includeIdeal
    infer_instance
  let f := includeIdeal (withPole P).obj J
  have m : IsIso (e.hom ≫ F.map f) := by
    unfold f
    rw [w]
    infer_instance
  have m₀ := IsIso.of_isIso_comp_left e.hom (F.map f)
  change IsIso (F.map ((poleDuality P).inv ≫ f))
  rw [Functor.map_comp]
  infer_instance

theorem included_iff (r : J.comap g = ⊤) (j : (withPole P).obj ⟶ V) (q : V ⟶ W) :
    (Scheme.Modules.pullback g).map ((asTwisted P j ≫ includeIdeal V J) ≫ q) = 0 ↔
    (Scheme.Modules.pullback g).map (j ≫ q) = 0 := by
  let _ := invertible_away P g r
  rw [include_twisted,Category.assoc,Functor.map_comp]
  exact ⟨fun t => (cancel_epi _).mp (t.trans (Limits.comp_zero).symm),
    fun t => by rw [t,Limits.comp_zero]⟩
end

section
/-! Independence on the point after twisting implies independence before twisting -/
theorem zero_twisted (i : (withPole P).obj ⟶ V)
    (h : (Scheme.Modules.pullback g).map i = 0) :
    (Scheme.Modules.pullback g).map (asTwisted P i) = 0 := by
  rw [asTwisted,Functor.map_comp,Functor.Monoidal.map_whiskerRight,h]
  have s : (0 : (Scheme.Modules.pullback g).obj (withPole P).obj ⟶
      (Scheme.Modules.pullback g).obj V) ▷ (Scheme.Modules.pullback g).obj J.sheaf = 0 :=
    (tensorRight _).map_zero _ _
  rw [s,zero_comp,Limits.comp_zero,Limits.comp_zero]

theorem twisted_slide (i a : (withPole P).obj ⟶ V) (t : K) :
    asTwisted P (slide i a t) = slide (asTwisted P i) (asTwisted P a) t := by
  let F := tensorRight J.sheaf
  let _ : F.IsEquivalence := twist_equiv P
  let _ : F.Additive := F.additive_of_preserves_binary_products
  let E : InvertibleSheaf X := ⟨J.sheaf, by rw [← P.toInvertibleSheaf_obj]; exact P.toInvertibleSheaf.property⟩
  have w (x : Γ(X,⊤)) :
      F.map (V.globalSectionsSmul x) = (F.obj V).globalSectionsSmul x := scalar_right E V x
  change (poleDuality P).inv ≫ F.map (slide i a t) = slide
    ((poleDuality P).inv ≫ F.map i) ((poleDuality P).inv ≫ F.map a) t
  rw [slide,slide,Functor.map_add,Functor.map_comp,w,Preadditive.comp_add,Category.assoc]

theorem free_twisted (i a : (withPole P).obj ⟶ V)
    (s : freeAtPoint J K (asTwisted P i) (asTwisted P a)) : freeAtPoint J K i a := by
  refine ⟨fun h => s.1 (zero_twisted P J.subschemeι i h),?_⟩
  intro t h
  apply s.2 t
  rw [← twisted_slide]
  exact zero_twisted P J.subschemeι _ h
end

section
/-! Descending exactness for a prescribed subline after a twist at the point -/
theorem twisted_short (i : (withPole P).obj ⟶ V) (L : InvertibleSheaf X)
    (s : extendsTo (asTwisted P i) L.obj) :
    ∃ M : InvertibleSheaf X, extendsTo i M.obj := by
  let F := tensorRight J.sheaf
  let _ : F.IsEquivalence := twist_equiv P
  let M := clearQuotient P.toInvertibleSheaf L
  let e : F.obj M.obj ≅ L.obj :=
    (α_ L.obj (withPole P).obj J.sheaf) ≪≫ (L.obj ◁ᵢ poleDuality P) ≪≫ ρ_ L.obj
  obtain ⟨q,w,d⟩ := s
  let π : V ⟶ M.obj := F.preimage (q ≫ e.inv)
  have y : F.map π ≫ e.hom = q := by rw [show F.map π = _ from F.map_preimage _,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]
  have z : i ≫ π = 0 := by
    apply F.map_injective
    rw [Functor.map_comp,Functor.map_zero]
    apply (cancel_mono e.hom).mp
    rw [Category.assoc,y,zero_comp]
    apply (cancel_epi (poleDuality P).inv).mp
    rw [← Category.assoc,Limits.comp_zero]
    exact w
  let S := ShortComplex.mk _ _ z
  let b : S.map F ≅ ShortComplex.mk _ _ w :=
    ShortComplex.isoMk (poleDuality P) (Iso.refl _) e (by
        change (poleDuality P).hom ≫ asTwisted P i = F.map i ≫ 𝟙 _
        rw [asTwisted,Iso.hom_inv_id_assoc,Category.comp_id]
        rfl) ((Category.id_comp _).trans y.symm)
  have u := ShortComplex.shortExact_of_iso b.symm d
  exact ⟨M,π,z,ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful F).mp u.exact)
    (F.mono_of_mono_map u.mono_f) (F.epi_of_epi_map u.epi_g)⟩
end

section
/-! It suffices to find sections in the original projected kernel on V twisted by the pole ideal -/
theorem two_of_twisted (I : X.IdealSheafData) (q : V ⟶ W)
    (r : J.comap I.subschemeι = ⊤)
    (s t : 𝟙_ X.Modules ⟶ V ⊗ J.sheaf) (L : InvertibleSheaf X)
    (u : extendsTo s L.obj) (m : freeAtPoint J K s t)
    (v : (Scheme.Modules.pullback I.subschemeι).map ((s ≫ includeIdeal V J) ≫ q) = 0)
    (w : (Scheme.Modules.pullback I.subschemeι).map ((t ≫ includeIdeal V J) ≫ q) = 0) :
    twoArrows K P I q := by
  have a := recovers_twisted P s
  have b := recovers_twisted P t
  obtain ⟨M,d⟩ := twisted_short P (fromTwisted P s) L (by rw [a]; exact u)
  exact ⟨fromTwisted P s,fromTwisted P t,M,d,
    free_twisted P _ _ (by rw [a,b]; exact m),
    (included_iff P I.subschemeι r (fromTwisted P s) q).mp (by rw [a]; exact v),
    (included_iff P I.subschemeι r (fromTwisted P t) q).mp (by rw [b]; exact w)⟩
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
