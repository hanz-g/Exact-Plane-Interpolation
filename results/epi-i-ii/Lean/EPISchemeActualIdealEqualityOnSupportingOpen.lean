import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! If both actual ideals are supported in W, equality of their actual
affine ideal components inside W suffices globally. Equality of supports
alone is not an ideal comparison. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace EPI.SchemeActualIdealEqualityOnSupportingOpen

universe u

private theorem ideal_eq_top_of_off_support
    {Y : Scheme.{u}} (I : Y.IdealSheafData) (U : Y.affineOpens)
    (hU : U.val ≤ I.support.compl) : I.ideal U = ⊤ := by
  apply (Ideal.eq_top_iff_one (I.ideal U)).mpr
  rw [← I.sections_eq_ideal U]
  exact (I.one_mem_sections_iff_le_support_compl U.val).mpr hU

/-- Glue actual ideal equality on a supporting open and the unit ideals on
the complement of both supports. No assertion about an ideal from topology alone. -/
theorem idealSheaf_eq_of_support_and_affine_eq_on_open
    {Y : Scheme.{u}} (I J : Y.IdealSheafData) (W : Y.Opens)
    (hI : (I.support : Set Y) ⊆ (W : Set Y))
    (hJ : (J.support : Set Y) ⊆ (W : Set Y))
    (hLocal : ∀ U : Y.affineOpens, U.val ≤ W → I.ideal U = J.ideal U) : I = J := by
  let V : Y.Opens := I.support.compl ⊓ J.support.compl
  let A := {U : Y.affineOpens // U.val ≤ W ∨ U.val ≤ V}
  let U : A → Y.affineOpens := Subtype.val
  have hCover : (⨆ i, (U i).val) = (⊤ : Y.Opens) := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ W
    · obtain ⟨_, ⟨Z, hZ, rfl⟩, hxZ, hZW⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨Z, hZ⟩, Or.inl hZW⟩, hxZ⟩
    · have hxV : x ∈ V := TopologicalSpace.Opens.mem_inf.mpr
        ⟨fun h => hx (hI h), fun h => hx (hJ h)⟩
      obtain ⟨_, ⟨Z, hZ, rfl⟩, hxZ, hZV⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨Z, hZ⟩, Or.inr hZV⟩, hxZ⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U hCover ?_
  intro i
  rcases i.property with hi | hi
  · exact hLocal (U i) hi
  · exact (ideal_eq_top_of_off_support I (U i) (hi.trans inf_le_left)).trans
      (ideal_eq_top_of_off_support J (U i) (hi.trans inf_le_right)).symm

end EPI.SchemeActualIdealEqualityOnSupportingOpen
