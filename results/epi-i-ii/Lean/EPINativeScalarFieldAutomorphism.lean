import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.FieldTheory.IntermediateField.Basic

/-! Actual field automorphism of a Cartesian scalar extension.
The automorphism is the unique morphism of the same pullback
scheme inducing the supplied base automorphism and preserving
its projection to the original scheme. It preserves each
literal inverse-image original ideal sheaf, in particular
every original boundary component. No new marking or prime
is independently chosen. -/
namespace EPI.NativeScalarFieldAutomorphism
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {X X' : Scheme.{u}}

theorem actual_native_cartesian_field_automorphism
    (π : X ⟶ Spec (CommRingCat.of k))
    (π' : X' ⟶ Spec (CommRingCat.of L))
    (g : X' ⟶ X)
    (H : IsPullback g π' π (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (σ : L ≃ₐ[k] L) :
    ∃ e : X' ≅ X',
      e.hom ≫ g = g ∧ e.inv ≫ g = g ∧
      e.hom ≫ π' = π' ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
      e.inv ≫ π' = π' ≫ Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ∧
      ∀ I : X.IdealSheafData,
        (I.comap g).comap e.hom = I.comap g ∧ (I.comap g).comap e.inv = I.comap g := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let s := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let t := Spec.map (CommRingCat.ofHom σ.symm.toRingHom)
  have ha (τ : L ≃ₐ[k] L) : Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ a = a := by
    have hr : CommRingCat.ofHom (algebraMap k L) ≫ CommRingCat.ofHom τ.toRingHom =
        CommRingCat.ofHom (algebraMap k L) := by
      ext x
      exact τ.commutes x
    change Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) = _
    rw [← Spec.map_comp,hr]
  have hst : s ≫ t = 𝟙 _ := by
    have hr : CommRingCat.ofHom σ.symm.toRingHom ≫ CommRingCat.ofHom σ.toRingHom = 𝟙 _ := by
      ext x
      exact σ.apply_symm_apply x
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom σ.symm.toRingHom) = _
    rw [← Spec.map_comp,hr,Spec.map_id]
  have hts : t ≫ s = 𝟙 _ := by
    have hr : CommRingCat.ofHom σ.toRingHom ≫ CommRingCat.ofHom σ.symm.toRingHom = 𝟙 _ := by
      ext x
      exact σ.symm_apply_apply x
    change Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) = _
    rw [← Spec.map_comp,hr,Spec.map_id]
  have hs : s ≫ a = a := ha σ
  have ht : t ≫ a = a := ha σ.symm
  have hF : g ≫ π = (π' ≫ s) ≫ a := by
    rw [Category.assoc,hs]
    exact H.w
  have hG : g ≫ π = (π' ≫ t) ≫ a := by
    rw [Category.assoc,ht]
    exact H.w
  let F := H.lift g (π' ≫ s) hF
  let G := H.lift g (π' ≫ t) hG
  have hFg : F ≫ g = g := H.lift_fst _ _ _
  have hGg : G ≫ g = g := H.lift_fst _ _ _
  have hFπ : F ≫ π' = π' ≫ s := H.lift_snd _ _ _
  have hGπ : G ≫ π' = π' ≫ t := H.lift_snd _ _ _
  have hFG : F ≫ G = 𝟙 _ := by
    apply H.hom_ext
    · rw [Category.assoc,hGg,hFg,Category.id_comp]
    · calc
        _ = F ≫ (G ≫ π') := Category.assoc _ _ _
        _ = F ≫ (π' ≫ t) := congrArg (F ≫ ·) hGπ
        _ = (F ≫ π') ≫ t := (Category.assoc _ _ _).symm
        _ = (π' ≫ s) ≫ t := congrArg (· ≫ t) hFπ
        _ = π' ≫ (s ≫ t) := Category.assoc _ _ _
        _ = _ := by rw [hst,Category.comp_id,Category.id_comp]
  have hGF : G ≫ F = 𝟙 _ := by
    apply H.hom_ext
    · rw [Category.assoc,hFg,hGg,Category.id_comp]
    · calc
        _ = G ≫ (F ≫ π') := Category.assoc _ _ _
        _ = G ≫ (π' ≫ s) := congrArg (G ≫ ·) hFπ
        _ = (G ≫ π') ≫ s := (Category.assoc _ _ _).symm
        _ = (π' ≫ t) ≫ s := congrArg (· ≫ s) hGπ
        _ = π' ≫ (t ≫ s) := Category.assoc _ _ _
        _ = _ := by rw [hts,Category.comp_id,Category.id_comp]
  let e : X' ≅ X' := ⟨F,G,hFG,hGF⟩
  refine ⟨e,hFg,hGg,hFπ,hGπ,?_⟩
  intro I
  constructor
  · change (I.comap g).comap F = _
    rw [← comap_comp,hFg]
  · change (I.comap g).comap G = _
    rw [← comap_comp,hGg]

end
end EPI.NativeScalarFieldAutomorphism
