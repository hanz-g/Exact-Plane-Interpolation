import BiranIINativeOrderedDistinctConfiguration
import BiranIINativeDistinctFieldSectionSupport
import Mathlib.Data.Fintype.EquivFin

/-! From a point of the actual ordered distinct configuration over F,
obtain its actual labelled closed sections on the given Cartesian
surface X_F, through the given pullback square. The same actual
projections give the marks; no arbitrary roster is substituted. -/
namespace BiranII.NativeOrderedCartesianMarkedSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeDistinctFieldSectionSupport
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def configurationMark {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of F))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    {I : Type u} [Fintype I]
    (t : Spec (CommRingCat.of F) ⟶ orderedPower (X ↘ Spec (CommRingCat.of k)) (Fintype.card I))
    (ht : t ≫ orderedGround (X ↘ Spec (CommRingCat.of k)) (Fintype.card I) =
      Spec.map (CommRingCat.ofHom (algebraMap k F))) (i : I) :
    Spec (CommRingCat.of F) ⟶ Y :=
  H.lift (t ≫ orderedProjection (X ↘ Spec (CommRingCat.of k)) (Fintype.card I)
    (Fintype.equivFin I i)) (𝟙 _) (by
      rw [Category.assoc,orderedProjection_ground,ht,Category.id_comp])

theorem actual_ordered_configuration_marks {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of F))]
    [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    {I : Type u} [Fintype I]
    (t : Spec (CommRingCat.of F) ⟶ orderedPower (X ↘ Spec (CommRingCat.of k)) (Fintype.card I))
    (ht : t ≫ orderedGround (X ↘ Spec (CommRingCat.of k)) (Fintype.card I) =
      Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (x : Spec (CommRingCat.of F))
    (hd : t x ∈ orderedDistinctOpen (X ↘ Spec (CommRingCat.of k)) (Fintype.card I)) :
    let m (i : I) := configurationMark g H t ht i
    (∀ i, m i ≫ g = t ≫ orderedProjection (X ↘ Spec (CommRingCat.of k)) (Fintype.card I)
      (Fintype.equivFin I i)) ∧
    (∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of F)) = 𝟙 _) ∧
    (∀ i, IsClosedImmersion (m i)) ∧
    Pairwise (fun i j => Disjoint (((m i).ker).support : Set ↥Y) (((m j).ker).support : Set ↥Y)) := by
  intro m
  have hg (i : I) : m i ≫ g = t ≫ orderedProjection (X ↘ Spec (CommRingCat.of k))
      (Fintype.card I) (Fintype.equivFin I i) := H.lift_fst _ _ _
  have hm (i : I) : m i ≫ (Y ↘ Spec (CommRingCat.of F)) = 𝟙 _ := H.lift_snd _ _ _
  have hTin := (actual_field_point_in_configuration_iff
    (X ↘ Spec (CommRingCat.of k)) (Fintype.card I) t x).1 hd
  have hInj : Function.Injective m := by
    intro i j hij
    apply (Fintype.equivFin I).injective
    exact hTin ((hg i).symm.trans ((congrArg (fun f => f ≫ g) hij).trans (hg j)))
  obtain ⟨hc,hs⟩ := actual_native_distinct_field_section_support
    (Y ↘ Spec (CommRingCat.of F)) m hm hInj
  exact ⟨hg,hm,hc,hs⟩
end
end BiranII.NativeOrderedCartesianMarkedSections
