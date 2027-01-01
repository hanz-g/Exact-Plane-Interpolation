import BiranIINativeFiniteOrderedParameterGeometry
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The native ordered affine parameter product splits at its first label and the exact tail
roster. This is an actual scheme isomorphism preserving all projections, not a substitute tensor
ring or external point product. -/
namespace BiranII.NativeOrderedParameterSplit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeFiniteOrderedParameterRing BiranII.NativeFiniteOrderedParameterGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k : Type u} [CommRing k]

theorem actual_native_ordered_parameter_hom_ext {n : ℕ}
    (A : Fin n → CommAlgCat.{u} k) {Z : Scheme.{u}}
    (f g : Z ⟶ orderedParameterScheme A)
    (hG : f ≫ orderedParameterGround A = g ≫ orderedParameterGround A)
    (hP : ∀ i, f ≫ orderedParameterProjection A i = g ≫ orderedParameterProjection A i) :
    f = g := by
  obtain ⟨_,_,hu⟩ := actual_ordered_parameter_scheme_product A
    (g ≫ orderedParameterGround A) (fun i => g ≫ orderedParameterProjection A i) (by
      intro i
      rw [Category.assoc,orderedParameterProjection_ground])
  exact (hu f ⟨hG,hP⟩).trans (hu g ⟨rfl,fun _ => rfl⟩).symm

theorem actual_native_ordered_parameter_empty_ground_iso
    (A : Fin 0 → CommAlgCat.{u} k) : IsIso (orderedParameterGround A) := by
  obtain ⟨g,hg,_⟩ := actual_ordered_parameter_scheme_product A
    (𝟙 (Spec (.of k))) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have h : orderedParameterGround A ≫ g = 𝟙 _ := by
    apply actual_native_ordered_parameter_hom_ext A
    · rw [Category.assoc,hg.1,Category.comp_id,Category.id_comp]
    · intro i
      exact Fin.elim0 i
  exact ⟨⟨g,h,hg.1⟩⟩

theorem actual_native_ordered_parameter_split_first {n : ℕ}
    (A : Fin (n+1) → CommAlgCat.{u} k) :
    let A' : Fin n → CommAlgCat.{u} k := fun i => A i.succ
    let g₀ : Spec (CommRingCat.of (A 0)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (A 0)))
    let g' := orderedParameterGround A'
    ∃ e : orderedParameterScheme A ≅ pullback g₀ g',
      e.hom ≫ pullback.fst g₀ g' = orderedParameterProjection A 0 ∧
      (∀ i, (e.hom ≫ pullback.snd g₀ g') ≫ orderedParameterProjection A' i =
        orderedParameterProjection A i.succ) ∧
      (e.hom ≫ pullback.snd g₀ g') ≫ g' = orderedParameterGround A := by
  intro A' g₀ g'
  obtain ⟨t,ht,_⟩ := actual_ordered_parameter_scheme_product A' (orderedParameterGround A)
    (fun i => orderedParameterProjection A i.succ)
    (fun i => orderedParameterProjection_ground A i.succ)
  let P : Scheme.{u} := pullback g₀ g'
  let a : P ⟶ Spec (CommRingCat.of (A 0)) := pullback.fst g₀ g'
  let b : P ⟶ orderedParameterScheme A' := pullback.snd g₀ g'
  have hComm : orderedParameterProjection A 0 ≫ g₀ = t ≫ g' :=
    (orderedParameterProjection_ground A 0).trans ht.1.symm
  let f : orderedParameterScheme A ⟶ P :=
    pullback.lift (orderedParameterProjection A 0) t hComm
  have hf₀ : f ≫ a = orderedParameterProjection A 0 :=
    pullback.lift_fst (orderedParameterProjection A 0) t hComm
  have hf' : f ≫ b = t :=
    pullback.lift_snd (orderedParameterProjection A 0) t hComm
  let m (i : Fin (n+1)) : P ⟶ Spec (CommRingCat.of (A i)) :=
    Fin.cases (motive := fun i => P ⟶ Spec (CommRingCat.of (A i))) a
      (fun j => b ≫ orderedParameterProjection A' j) i
  let q : P ⟶ Spec (.of k) := a ≫ g₀
  have hm (i : Fin (n+1)) :
      m i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A i))) = q := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (b ≫ orderedParameterProjection A' j) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (A' j))) = a ≫ g₀
      rw [Category.assoc,orderedParameterProjection_ground]
      exact (pullback.condition (f := g₀) (g := g')).symm
  obtain ⟨g,hg,_⟩ := actual_ordered_parameter_scheme_product A q m hm
  have hg₀ : g ≫ orderedParameterProjection A 0 = a := hg.2 0
  have hg' (i : Fin n) : g ≫ orderedParameterProjection A i.succ =
      b ≫ orderedParameterProjection A' i := hg.2 i.succ
  have hG : f ≫ q = orderedParameterGround A := by
    change f ≫ a ≫ g₀ = orderedParameterGround A
    rw [← Category.assoc,hf₀]
    exact orderedParameterProjection_ground A 0
  have hfg : f ≫ g = 𝟙 _ := by
    apply actual_native_ordered_parameter_hom_ext A
    · rw [Category.assoc,hg.1,hG,Category.id_comp]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Category.assoc,hg₀,hf₀,Category.id_comp]
      · rw [Category.assoc,hg',← Category.assoc,hf',ht.2,Category.id_comp]
  have hgt : g ≫ t = b := by
    apply actual_native_ordered_parameter_hom_ext A'
    · change (g ≫ t) ≫ g' = b ≫ g'
      rw [Category.assoc,ht.1,hg.1]
      exact pullback.condition
    · intro i
      rw [Category.assoc,ht.2,hg']
  have hgf : g ≫ f = 𝟙 _ := by
    apply pullback.hom_ext
    · change (g ≫ f) ≫ a = 𝟙 P ≫ a
      rw [Category.assoc,hf₀,hg₀,Category.id_comp]
    · change (g ≫ f) ≫ b = 𝟙 P ≫ b
      rw [Category.assoc,hf',hgt,Category.id_comp]
  refine ⟨⟨f,g,hfg,hgf⟩,hf₀,?_,?_⟩
  · intro i
    exact (congrArg (fun r => r ≫ orderedParameterProjection A' i) hf').trans (ht.2 i)
  · exact (congrArg (fun r => r ≫ g') hf').trans ht.1

end
end BiranII.NativeOrderedParameterSplit
