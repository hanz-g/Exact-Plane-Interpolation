import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The actual distinct field-valued marked sections have disjoint
ideal-sheaf supports. This removes any independent support-disjointness
assumption from the true ordered configuration space. -/
namespace BiranII.NativeDistinctFieldSectionSupport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_distinct_field_section_support {F : Type u} [Field F] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of F)) {I : Type u}
    (m : I → (Spec (CommRingCat.of F) ⟶ Y))
    (hm : ∀ i, m i ≫ p = 𝟙 _) (hinj : Function.Injective m) :
    (∀ i, IsClosedImmersion (m i)) ∧
    Pairwise (fun i j => Disjoint (((m i).ker).support : Set ↥Y)
      (((m j).ker).support : Set ↥Y)) := by
  let _ : ∀ i, IsClosedImmersion (m i) := fun i =>
    isClosedImmersion_of_comp_eq_id p (m i) (hm i)
  refine ⟨fun i => inferInstanceAs (IsClosedImmersion (m i)),?_⟩
  intro i j hij
  have hSupp (a : I) : (((m a).ker).support : Set ↥Y) = Set.range (m a) := by
    rw [Scheme.Hom.support_ker,(m a).isClosedEmbedding.isClosed_range.closure_eq]
  rw [hSupp i,hSupp j,Set.disjoint_left]
  rintro y ⟨xi,rfl⟩ ⟨xj,hx⟩
  let q := pullback.fst (m i) (m j)
  have hq : xi ∈ Set.range q := by
    change xi ∈ Set.range (pullback.fst (m i) (m j))
    rw [Scheme.Pullback.range_fst]
    exact ⟨xj,hx⟩
  obtain ⟨z,hz⟩ := hq
  let _ : Surjective q := ⟨fun x => ⟨z,hz.trans (Subsingleton.elim xi x)⟩⟩
  let _ : IsClosedImmersion q := by
    dsimp only [q]
    infer_instance
  let _ : IsIso q := isIso_of_isClosedImmersion_of_surjective q
  let r := inv q ≫ pullback.snd (m i) (m j)
  have hr : r ≫ m j = m i := by
    dsimp only [r]
    rw [Category.assoc,← pullback.condition,← Category.assoc]
    change (inv q ≫ q) ≫ m i = m i
    simp
  have hrId : r = 𝟙 (Spec (CommRingCat.of F)) := by
    calc
      r = r ≫ (m j ≫ p) := by rw [hm j,Category.comp_id]
      _ = (r ≫ m j) ≫ p := (Category.assoc _ _ _).symm
      _ = _ := by rw [hr,hm i]
  have hEq : m i = m j := hr.symm.trans (by rw [hrId,Category.id_comp])
  exact hij (hinj hEq)
end
end BiranII.NativeDistinctFieldSectionSupport
