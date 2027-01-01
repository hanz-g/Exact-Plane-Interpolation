import BiranIINativeOrderedSchemePower
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The genuine ordered distinct-point configuration is obtained by
removing all pairwise scheme diagonals, not by comparing topological
projections to the original surface. Over every field this is exactly
distinctness of the actual field-valued marked maps. -/
namespace BiranII.NativeOrderedDistinctConfiguration
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.NativeOrderedSchemePower
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X S : Scheme.{u}}

def orderedPair (p : X ⟶ S) (n : ℕ) (i j : Fin n) :
    orderedPower p n ⟶ pullback p p :=
  pullback.lift (orderedProjection p n i) (orderedProjection p n j)
    ((orderedProjection_ground p n i).trans (orderedProjection_ground p n j).symm)

theorem orderedPair_fst (p : X ⟶ S) (n : ℕ) (i j : Fin n) :
    orderedPair p n i j ≫ pullback.fst p p = orderedProjection p n i :=
  pullback.lift_fst _ _ _

theorem orderedPair_snd (p : X ⟶ S) (n : ℕ) (i j : Fin n) :
    orderedPair p n i j ≫ pullback.snd p p = orderedProjection p n j :=
  pullback.lift_snd _ _ _

def outsideDiagonal (p : X ⟶ S) [IsSeparated p] : (pullback p p).Opens :=
  ⟨(Set.range (pullback.diagonal p))ᶜ,
    (pullback.diagonal p).isClosedEmbedding.isClosed_range.isOpen_compl⟩

def orderedDistinctOpen (p : X ⟶ S) [IsSeparated p] (n : ℕ) : (orderedPower p n).Opens :=
  ⨅ a : {a : Fin n × Fin n // a.1 ≠ a.2},
    orderedPair p n a.val.1 a.val.2 ⁻¹ᵁ outsideDiagonal p

private theorem pair_diagonal_of_eq {Z : Scheme.{u}} (p : X ⟶ S)
    (n : ℕ) (i j : Fin n) (t : Z ⟶ orderedPower p n)
    (h : t ≫ orderedProjection p n i = t ≫ orderedProjection p n j) :
    t ≫ orderedPair p n i j = (t ≫ orderedProjection p n i) ≫ pullback.diagonal p := by
  apply pullback.hom_ext
  · simp only [Category.assoc,orderedPair_fst,pullback.diagonal_fst,Category.comp_id]
  · simpa only [Category.assoc,orderedPair_snd,pullback.diagonal_snd,Category.comp_id] using h.symm

/-- A point of a field-valued map lands on the actual diagonal exactly when
the two component morphisms (not merely their underlying images in X) agree. -/
theorem actual_field_point_on_diagonal_iff {F : Type u} [Field F]
    (p : X ⟶ S) [IsSeparated p] (n : ℕ) (i j : Fin n)
    (t : Spec (CommRingCat.of F) ⟶ orderedPower p n) (x : Spec (CommRingCat.of F)) :
    orderedPair p n i j (t x) ∈ Set.range (pullback.diagonal p) ↔
      t ≫ orderedProjection p n i = t ≫ orderedProjection p n j := by
  constructor
  · intro hx
    let f := t ≫ orderedPair p n i j
    let g := pullback.diagonal p
    let q := pullback.fst f g
    have hq : x ∈ Set.range q := by
      change x ∈ Set.range (pullback.fst f g)
      rw [Scheme.Pullback.range_fst]
      exact hx
    obtain ⟨y, hy⟩ := hq
    let _ : Surjective q := ⟨fun z => ⟨y,hy.trans (Subsingleton.elim x z)⟩⟩
    let _ : IsClosedImmersion q := by
      dsimp only [q]
      infer_instance
    let _ : IsIso q := isIso_of_isClosedImmersion_of_surjective q
    let r := inv q ≫ pullback.snd f g
    have hr : r ≫ g = f := by
      dsimp only [r]
      rw [Category.assoc,← pullback.condition,← Category.assoc]
      change (inv q ≫ q) ≫ f = f
      simp
    have hi : r = t ≫ orderedProjection p n i := by
      calc
        r = (r ≫ g) ≫ pullback.fst p p := by simp [g,Category.assoc]
        _ = f ≫ pullback.fst p p := by rw [hr]
        _ = t ≫ orderedProjection p n i := by
          dsimp only [f]
          rw [Category.assoc,orderedPair_fst]
    have hj : r = t ≫ orderedProjection p n j := by
      calc
        r = (r ≫ g) ≫ pullback.snd p p := by simp [g,Category.assoc]
        _ = f ≫ pullback.snd p p := by rw [hr]
        _ = t ≫ orderedProjection p n j := by
          dsimp only [f]
          rw [Category.assoc,orderedPair_snd]
    exact hi.symm.trans hj
  · intro h
    refine ⟨(t ≫ orderedProjection p n i) x,?_⟩
    exact (congrArg (fun a : Spec (CommRingCat.of F) ⟶ pullback p p => a x)
      (pair_diagonal_of_eq p n i j t h)).symm

theorem actual_field_point_in_configuration_iff {F : Type u} [Field F]
    (p : X ⟶ S) [IsSeparated p] (n : ℕ)
    (t : Spec (CommRingCat.of F) ⟶ orderedPower p n) (x : Spec (CommRingCat.of F)) :
    t x ∈ orderedDistinctOpen p n ↔
      Function.Injective (fun i => t ≫ orderedProjection p n i) := by
  change t x ∈ (↑(⨅ a : {a : Fin n × Fin n // a.1 ≠ a.2},
    orderedPair p n a.val.1 a.val.2 ⁻¹ᵁ outsideDiagonal p) : Set _) ↔ _
  rw [Opens.coe_iInf,Set.mem_iInter]
  constructor
  · intro h i j hij
    by_contra hne
    have hn := h ⟨(i,j),hne⟩
    change orderedPair p n i j (t x) ∉ Set.range (pullback.diagonal p) at hn
    exact hn ((actual_field_point_on_diagonal_iff p n i j t x).2 hij)
  · intro hinj a
    change orderedPair p n a.val.1 a.val.2 (t x) ∉ Set.range (pullback.diagonal p)
    intro ha
    exact a.property (hinj ((actual_field_point_on_diagonal_iff p n _ _ t x).1 ha))

end
end BiranII.NativeOrderedDistinctConfiguration
