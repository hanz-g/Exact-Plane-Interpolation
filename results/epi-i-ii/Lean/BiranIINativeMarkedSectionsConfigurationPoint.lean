import BiranIINativeOrderedDistinctConfiguration
import Mathlib.Data.Fintype.EquivFin

/-! Realize the actual original formal-field labelled marked sections
as a genuine point of the ordered distinct configuration, preserving
both arrows of the original Cartesian ground. -/
namespace BiranII.NativeMarkedSectionsConfigurationPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_marked_sections_configuration_point {k F : Type u}
    [Field k] [Field F] [Algebra k F] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of F))]
    [IsSeparated (X ↘ Spec (CommRingCat.of k))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    {I : Type u} [Fintype I] (m : I → (Spec (CommRingCat.of F) ⟶ Y))
    (hm : ∀ i, m i ≫ (Y ↘ Spec (CommRingCat.of F)) = 𝟙 _)
    (hinj : Function.Injective m) :
    let p := X ↘ Spec (CommRingCat.of k)
    let n := Fintype.card I
    ∃ t : Spec (CommRingCat.of F) ⟶ orderedPower p n,
      t ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k F)) ∧
      (∀ i, t ≫ orderedProjection p n (Fintype.equivFin I i) = m i ≫ g) ∧
      ∀ x : Spec (CommRingCat.of F), t x ∈ orderedDistinctOpen p n := by
  intro p n
  let e := Fintype.equivFin I
  let a (j : Fin n) := m (e.symm j) ≫ g
  have hG (j : Fin n) :
      a j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
    change (m (e.symm j) ≫ g) ≫ (X ↘ Spec (CommRingCat.of k)) = _
    rw [Category.assoc,H.w,← Category.assoc,hm,Category.id_comp]
  obtain ⟨t,ht,_⟩ := actual_orderedPower_product p n
    (Spec.map (CommRingCat.ofHom (algebraMap k F))) a hG
  have hP (i : I) : t ≫ orderedProjection p n (e i) = m i ≫ g := by
    simpa only [a,Equiv.symm_apply_apply] using ht.2 (e i)
  have hInj : Function.Injective (fun j => t ≫ orderedProjection p n j) := by
    intro i j hij
    apply e.symm.injective
    apply hinj
    apply H.hom_ext
    · exact (ht.2 i).symm.trans (hij.trans (ht.2 j))
    · exact (hm _).trans (hm _).symm
  refine ⟨t,ht.1,hP,?_⟩
  intro x
  exact (actual_field_point_in_configuration_iff p n t x).2 hInj
end
end BiranII.NativeMarkedSectionsConfigurationPoint
