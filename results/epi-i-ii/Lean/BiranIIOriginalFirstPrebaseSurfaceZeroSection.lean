import BiranIIOriginalAbsoluteFirstCenterCover
import BiranIIOriginalPointedCoordinateGraph

/-! The true zero copy of the original surface in its original
parameter product, and the complement of the same marked labels. -/
namespace BiranII.OriginalFirstPrebaseSurfaceZeroSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFiniteSurfaceCenterSupport BiranII.OriginalAbsoluteFirstCenterCover
open BiranII.OriginalPointedCoordinateGraph
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))

private theorem parameter_zero_section_eq :
    parameterZero (k := k) ≫ originalParameterProjection k = 𝟙 (Spec (CommRingCat.of k)) :=
  original_zero_parameter_over_base k

def originalFirstPrebaseSurfaceZeroSection :
    Y ⟶ pullback π (originalParameterProjection k) :=
  pullback.lift (𝟙 Y) (π ≫ parameterZero (k := k)) (by
    rw [Category.id_comp, Category.assoc, parameter_zero_section_eq, Category.comp_id])

local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)
local notation "rY" => (pullback.fst π (originalParameterProjection k))
local notation "τY" => (pullback.snd π (originalParameterProjection k))

theorem actual_original_first_prebase_surface_zero_section_fst : sY ≫ rY = 𝟙 Y :=
  pullback.lift_fst _ _ _

theorem actual_original_first_prebase_surface_zero_section_cartesian :
    IsPullback sY π τY (parameterZero (k := k)) := by
  let z := parameterZero (k := k)
  have H : IsPullback rY τY π (originalParameterProjection k) :=
    IsPullback.of_hasPullback π (originalParameterProjection k)
  have hfst : sY ≫ rY = 𝟙 Y := actual_original_first_prebase_surface_zero_section_fst π
  have hsnd : sY ≫ τY = π ≫ z := pullback.lift_snd _ _ _
  have Houter : IsPullback (sY ≫ rY) π π (z ≫ originalParameterProjection k) := by
    rw [hfst]
    change IsPullback (𝟙 Y) π π (parameterZero (k := k) ≫ originalParameterProjection k)
    rw [parameter_zero_section_eq]
    exact IsPullback.of_id_fst
  exact Houter.of_right hsnd H

variable {ι : Type w} (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))

theorem actual_original_zero_roster_mark_is_surface_section (i : ι) :
    p i ≫ sY = originalSurfaceZeroRosterMark π p hbase i := by
  apply pullback.hom_ext
  · rw [Category.assoc, actual_original_first_prebase_surface_zero_section_fst, Category.comp_id]
    exact (pullback.lift_fst _ _ _).symm
  · have hsnd : sY ≫ τY = π ≫ parameterZero (k := k) := pullback.lift_snd _ _ _
    rw [Category.assoc, hsnd, ← Category.assoc (p i) π, hbase i, Category.id_comp]
    exact (pullback.lift_snd _ _ _).symm

theorem actual_original_first_prebase_zero_preimage_off_support [Finite ι]
    (I : (pullback π (originalParameterProjection k)).IdealSheafData)
    (hI : I = ⨅ i, (originalSurfaceZeroRosterMark π p hbase i).ker) :
    ((sY ⁻¹ᵁ originalAbsoluteFirstCenterOffSupport π I) : Set ↥Y) =
      (⋃ i, Set.range (p i))ᶜ := by
  let X := pullback π (originalParameterProjection k)
  let mark := originalSurfaceZeroRosterMark π p hbase
  have hSupport : (I.support : Set ↥X) = ⋃ i, Set.range (mark i) := by
    rcases isEmpty_or_nonempty ι with hempty | hne
    · let _ : IsEmpty ι := hempty
      have hTop : I = ⊤ := hI.trans (top_le_iff.mp (le_iInf fun i => isEmptyElim i))
      rw [hTop, Scheme.IdealSheafData.support_top]
      change (∅ : Set ↥X) = ⋃ i, Set.range (mark i)
      simp
    · let _ : Nonempty ι := hne
      exact actual_original_finite_surface_center_support π p hbase I hI
  have hfst (y : Y) : rY (sY y) = y :=
    (Scheme.Hom.comp_apply sY rY y).symm.trans
      (congrArg (fun f : Y ⟶ Y => f y) (actual_original_first_prebase_surface_zero_section_fst π))
  have hi : Function.Injective sY := by
    intro x y h
    exact (hfst x).symm.trans ((congrArg (fun z : X => rY z) h).trans (hfst y))
  have hm (i : ι) (t : Spec (CommRingCat.of k)) : sY (p i t) = mark i t :=
    (Scheme.Hom.comp_apply (p i) sY t).symm.trans
      (congrArg (fun f : Spec (CommRingCat.of k) ⟶ X => f t)
        (actual_original_zero_roster_mark_is_surface_section π p hbase i))
  ext y
  change sY y ∉ (I.support : Set ↥X) ↔ y ∉ ⋃ i, Set.range (p i)
  rw [hSupport]
  apply not_congr
  constructor
  · intro hy
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨i, t, hi ((hm i t).trans ht)⟩
  · intro hy
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨i, t, (hm i t).symm.trans (congrArg sY ht)⟩

end
end BiranII.OriginalFirstPrebaseSurfaceZeroSection
